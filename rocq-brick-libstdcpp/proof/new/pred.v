Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.auto.cpp.prelude.pred.
Require Import skylabs.auto.cpp.elpi.derive.bi.
Require Import skylabs.brick.libstdcpp.new.inc_new_cpp.
Require Export skylabs.brick.libstdcpp.new.model.
#[local] Set Primitive Projections.

cpp.enum "std::align_val_t" from source alias.

Section with_cpp.
  Context `{Σ : cpp_logic, source ⊧ σ}.

  (** The ownership of the allocator data structures.

   This would include ownership such as free lists and allocator data structures.
   In C++, these are generally ambient, so this is exposed as a predicate
   rather than a representation predicate.

   NOTE/TODO: The current interface exposes but does **not** use `allocatorP`,
   because doing so would effectively require
   threading this ownership everywhere which is not very ergonomic; however,
   formally, this makes the interface un-realizable.

   More investigation is needed to understand how to encapsulate this ownership
   (and other ownership like it). The most promising option to date is to use
   thread-local invariants, but this still introduces some level of verbosity.
   *)
  Parameter allocatorP : forall {σ : genv}, Qp -> mpred.
  #[only(fractional,fracvalid)] derive allocatorP.

  (** The allocation meta-data **owned by the allocator**.

      In a normal implementation of <<malloc>>, this is a few bytes before the
      returned pointer that stores meta data, e.g. the size of the allocation.

      [allocatedR q is_array alignment sz] also records the allocation form:
      [false] for <<operator new>> and [true] for <<operator new[]>>, and
      [None] for overloads without an alignment parameter or [Some al] for
      overloads passed [al]. Deallocation must match both, including the
      original alignment argument even when the address is more aligned.
      Since the receipt already pins the alignment argument, aligned
      deallocation does not separately require [alignedR].

      NOTE: While C++ often stores the size of the array next to a dynamically
      allocated array, the memory that backs this is **not** part of [allocatedR].
      That memory is owned by the C++ abstract machine.
   *)
  Parameter allocatedR : forall {σ : genv}, Qp -> bool -> option N -> N -> Rep.
  #[only(fractional,asfractional,fracvalid,timeless)] derive allocatedR.
  #[global] Instance: Cbn (Learn (any ==> learn_eq ==> learn_eq ==> learn_eq ==> learn_hints.fin) allocatedR).
  Proof. solve_learnable. Qed.

End with_cpp.

NES.Begin alloc.

  (** [tokenR_with_alignment ty alignment q] bundles the dynamic allocation
      token with its allocator resource, preserving the allocation overload's
      alignment argument.
   *)
  sl.lock
  Definition tokenR_with_alignment `{Σ : cpp_logic} {σ : genv}
      (ty : type) (alignment : option N) (q : Qp) : Rep :=
    Exists storage_p overhead sz,
      [| size_of _ ty = Some sz |] **
      new_token.R q {| new_token.alloc_ty := ty ; new_token.storage_ptr := storage_p ; new_token.overhead := overhead |} **
      pureR (storage_p .[ "unsigned char" ! -overhead ] |-> allocatedR q (is_array_type ty) alignment (overhead + sz)).
  #[only(fractional,asfractional,fracvalid,timeless)] derive new_token.R.
  #[only(fracvalid,timeless)] derive tokenR_with_alignment.

  (** The alignment argument that a global new-expression passes for [ty]:
      only over-aligned types use the aligned allocation functions
      (<https://eel.is/c++draft/expr.new#20>). A type is over-aligned if its
      alignment is greater than <<__STDCPP_DEFAULT_NEW_ALIGNMENT__>> of the
      ABI (<https://eel.is/c++draft/basic.align#3>). The hints
      [token_default_alignment_C] and [token_default_alignment_F] compute
      this value from the ABI of a concrete translation unit. *)
  Definition default_new_alignment `{Σ : cpp_logic} {σ : genv} (ty : type) : option N :=
    match align_of ty with
    | Some al => if (STDCPP_DEFAULT_NEW_ALIGNMENT (genv_abi σ) <? al)%N then Some al else None
    | None => None
    end.

  (** [tokenR ty q] is the token of an allocation by a global new-expression.
      Class-specific allocation functions may differ; use
      [tokenR_with_alignment] for those. *)
  Abbreviation tokenR ty q :=
    (tokenR_with_alignment ty (default_new_alignment ty) q) (only parsing).

  #[local] Open Scope string_scope. (* for IPM *)
  #[global] Instance tokenR_xxx `{Σ : cpp_logic} {σ : genv}
      (ty : type) (alignment : option N)
    : Fractional (tokenR_with_alignment ty alignment).
  Proof.
    rewrite tokenR_with_alignment.unlock.
    repeat first [ apply _
                 | apply fractional_exist; intros ].
    { apply observe_2_sep_l.
      apply observe_2_only_provable_impl.
      congruence. }
    { apply observe_2_exist; intros.
      apply observe_2_sep_r, observe_2_sep_l.
      iIntros "A B".
      iDestruct (observe_2 [| _ = _ |] with "A B") as "%".
      inversion H; eauto. }
    { do 2 (apply observe_2_exist; intros).
      apply observe_2_sep_r, observe_2_sep_l.
      iIntros "A B".
      iDestruct (observe_2 [| _ = _ |] with "A B") as "%".
      inversion H; eauto. }
  Qed.
  (* We should be able to derive this, but <<derive>> gets stuck trying to prove the above instance
  #[only(asfractional)] derive tokenR_with_alignment.
   *)

  #[global] Instance tokenR_asfractional `{Σ : cpp_logic} {σ : genv}
      (ty : type) (alignment : option N) (q : Qp) :
    AsFractional (tokenR_with_alignment ty alignment q)
      (tokenR_with_alignment ty alignment) q.
  Proof. solve_as_frac. Qed.
NES.End alloc.
