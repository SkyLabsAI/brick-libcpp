Require Import skylabs.auto.persistent.
Require Import skylabs.auto.cpp.hints.alignment.
Require Import skylabs.auto.cpp.hints.sizeof.
Require Import skylabs.auto.cpp.proof.
Require Import skylabs.auto.cpp.hints.new_delete.
Require Export skylabs.brick.libstdcpp.new.spec.
Require Import skylabs.brick.libstdcpp.new.inc_new_cpp.

#[only(lazy_unfold(global))] derive alloc.tokenR_with_alignment.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** ** Hints for proving [alloc.token] from [new_token.R].

     - <<_using_>> hints rely on [size_of _ ty = Some ...] to already be provable, while non
       <<using>> hints introduce this fact and have higher hint cost.
       This fact is otherwise lost because it is expressed within [alloc.token].
     - <<_0>> lemmas special case for non-array allocations which are common and ensure that
       the allocation overhead at the C++ level is 0. (Allocation overhead of the allocator-level is
       separately captured in [allocatedR].)
   *)
  #[program]
  Definition token_prove_using_C (p : ptr) (q : Qp) (alignment : option N)
      (storage_p : ptr) (overhead : N) (ty : type) (sz : N)
    (_ : size_of _ ty = Some sz) :=
    \cancelx
    \consuming p |-> new_token.R q (new_token.mk ty storage_p overhead)
    \proving p |-> alloc.tokenR_with_alignment ty alignment q
    \through storage_p .[ Tbyte ! -overhead ] |-> allocatedR q (is_array_type ty) alignment (overhead + sz)
    \end.
  Next Obligation.
    rewrite alloc.tokenR_with_alignment.unlock. work.
  Qed.

  #[program]
  Definition token_prove_C (p : ptr) (q : Qp) (alignment : option N)
      (storage_p : ptr) (overhead : N) (ty : type) :=
    \cancelx
    \consuming p |-> new_token.R q (new_token.mk ty storage_p overhead)
    \proving p |-> alloc.tokenR_with_alignment ty alignment q
    \deduce{sz} [| size_of _ ty = Some sz |]
    \through storage_p .[ Tbyte ! -overhead ] |-> allocatedR q (is_array_type ty) alignment (overhead + sz)
    \end.
  Next Obligation.
    intros; iIntros "X".
    iDestruct (observe [| exists sz, size_of _ _ = _ |] with "X") as "%"; first apply _.
    destruct H; simpl in *.
    rewrite alloc.tokenR_with_alignment.unlock. iDestruct "X" as "?"; work.
  Qed.

  (* special cases for the above two hints when the overhead is 0 *)
  #[program]
  Definition token_prove_using_0_C (p : ptr) (q : Qp) (alignment : option N)
      (storage_p : ptr) (ty : type) (sz : N)
    (_ : size_of _ ty = Some sz) :=
    \cancelx
    \consuming p |-> new_token.R q (new_token.mk ty storage_p 0)
    \proving p |-> alloc.tokenR_with_alignment ty alignment q
    \through storage_p |-> allocatedR q (is_array_type ty) alignment sz
    \end.
  Next Obligation.
    rewrite alloc.tokenR_with_alignment.unlock. work.
    normalize_ptrs. iStopProof; f_equiv. f_equiv. lia.
  Qed.

  #[program]
  Definition token_prove_0_C (p : ptr) (q : Qp) (alignment : option N)
      (storage_p : ptr) (ty : type) :=
    \cancelx
    \consuming p |-> new_token.R q (new_token.mk ty storage_p 0)
    \proving p |-> alloc.tokenR_with_alignment ty alignment q
    \deduce{sz} [| size_of _ ty = Some sz |]
    \through storage_p |-> allocatedR q (is_array_type ty) alignment sz
    \end.
  Next Obligation.
    intros; iIntros "X".
    iDestruct (observe [| exists sz, size_of _ _ = _ |] with "X") as "%"; first apply _.
    destruct H; simpl in *.
    rewrite alloc.tokenR_with_alignment.unlock. iDestruct "X" as "?"; work.
    normalize_ptrs. iStopProof; f_equiv; f_equiv; lia.
  Qed.


  (** ** Hints for proving [new_token.R] *)
  #[program]
  Definition token_use_non_array_C (p : ptr) (ty : type)
      (alignment : option N) (q : Qp) (_ : TCEq (is_array_type ty) false) :=
    \cancelx
    \consuming p |-> alloc.tokenR_with_alignment (σ:=σ) ty alignment q
    \proving{(storage_p : ptr) overhead} p |-> new_token.R q (new_token.mk ty storage_p overhead)
    \deduce{(storage_p' : ptr) sz} [| size_of _ ty = Some sz |]
    \deduce storage_p' |-> allocatedR q false alignment sz
    \through [| storage_p = storage_p' |]
    \through [| overhead = 0 |]%N
    \end.
  Next Obligation.
    intros * Harray.
    rewrite alloc.tokenR_with_alignment.unlock (proj1 (TCEq_eq _ _) Harray).
    iIntros "X"; iDestruct "X" as (????) "[X ?]".
    iDestruct (observe [| overhead = 0%N |] with "X") as "%".
    subst. normalize_ptrs.
    iExists storage_p.
    iDestruct "X" as "?".
    work.
  Qed.

  (* Like [token_use_non_array_C], but with the size computed on [tu]:
     otherwise [size_of] of a class type stays symbolic and cannot meet the
     concrete size passed to a sized deallocation function. *)
  #[program]
  Definition token_use_non_array_tu_C tu (p : ptr) (ty : type)
      (alignment : option N) (q : Qp) n (_ : TCEq (is_array_type ty) false)
      (_ : _size_of tu tu.(abi) ty =[Vm]=> Some n) :=
    \cancelx
    \preserving denoteModule tu
    \consuming p |-> alloc.tokenR_with_alignment (σ:=σ) ty alignment q
    \proving{(storage_p : ptr) overhead} p |-> new_token.R q (new_token.mk ty storage_p overhead)
    \deduce{(storage_p' : ptr)} storage_p' |-> allocatedR q false alignment n
    \through [| storage_p = storage_p' |]
    \through [| overhead = 0 |]%N
    \end.
  Next Obligation.
    intros * Harray Hn%RedEq_eq.
    rewrite alloc.tokenR_with_alignment.unlock (proj1 (TCEq_eq _ _) Harray).
    iIntros "[#M X]"; iDestruct "X" as (storage_p overhead sz Hsz) "[X R]".
    iDestruct (observe [| _ ⊧ _ |] with "M") as %Hmod.
    have ? : sz = n by have := @sizeof._size_of_ok tu σ Hmod ty n Hn; congruence.
    iDestruct (observe [| overhead = 0%N |] with "X") as "%".
    subst. normalize_ptrs.
    iExists storage_p. iDestruct "R" as "?".
    work. iExact "X".
  Qed.

  #[program]
  Definition token_use_array_C (p : ptr) (ty : type)
      (alignment : option N) (q : Qp) :=
    \cancelx
    \consuming p |-> alloc.tokenR_with_alignment (σ:=σ) ty alignment q
    \proving{(storage_p : ptr) overhead} p |-> new_token.R q (new_token.mk ty storage_p overhead)
    \deduce{(storage_p' : ptr) (overhead' : N) sz} [| size_of _ ty = Some sz |]
    \deduce storage_p' .[ Tbyte ! -overhead' ] |-> allocatedR q (is_array_type ty) alignment (overhead' + sz)
    \through [| storage_p = storage_p' |]
    \through [| overhead = overhead' |]%N
    \end.
  Next Obligation.
    rewrite alloc.tokenR_with_alignment.unlock. work.
    iExists storage_p.
    work.
    iExists overhead. work.
  Qed.

  #[global] Instance alloc_token_new_token_learnable ty alignment q q' a b c :
    Learnable (alloc.tokenR_with_alignment ty alignment q) (new_token.R q' (new_token.mk a b c)) [ty = a].
  Proof. solve_learnable. Qed.
  #[global] Instance token_learn : Cbn (Learn (learn_eq ==> learn_eq ==> learn_eq ==> any ==> learn_hints.fin) alloc.tokenR_with_alignment).
  Proof. solve_learnable. Qed.

  (** [alloc.default_new_alignment] from the ABI of [tu], or [None] if the
      alignment of [ty] is not known. The hints below compute it with one
      [vm_compute]. *)
  Definition default_new_alignment_tu (tu : translation_unit) (ty : type)
    : option (option N) :=
    (fun al => if (STDCPP_DEFAULT_NEW_ALIGNMENT tu.(abi) <? al)%N then Some al else None)
      <$> _align_of tu tu.(abi) ty.

  Lemma default_new_alignment_tu_ok tu ty oal :
    tu ⊧ σ ->
    default_new_alignment_tu tu ty = Some oal ->
    alloc.default_new_alignment ty = oal.
  Proof.
    rewrite /default_new_alignment_tu => ? /fmap_Some [al [Hal ->]].
    by rewrite /alloc.default_new_alignment (_align_of_ok _ _ _ Hal) (genv_abi_tu tu).
  Qed.

  (** Resolve the alignment of a [tokenR] (see [alloc.default_new_alignment]). *)
  #[program]
  Definition token_default_alignment_C tu (p : ptr) ty q oal
    (_ : default_new_alignment_tu tu ty =[Vm]=> Some oal) :=
    \cancelx
    \preserving denoteModule tu
    \proving p |-> alloc.tokenR_with_alignment ty (alloc.default_new_alignment ty) q
    \through p |-> alloc.tokenR_with_alignment ty oal q
    \end.
  Next Obligation.
    intros * Hal%RedEq_eq. iIntros "#M T".
    iDestruct (observe [| _ ⊧ _ |] with "M") as %?.
    by rewrite (default_new_alignment_tu_ok _ _ _ _ Hal).
  Qed.

  #[program]
  Definition token_default_alignment_F tu (p : ptr) ty q oal
    (_ : default_new_alignment_tu tu ty =[Vm]=> Some oal) :=
    \fwd
    \preserving denoteModule tu
    \using p |-> alloc.tokenR_with_alignment ty (alloc.default_new_alignment ty) q
    \deduce p |-> alloc.tokenR_with_alignment ty oal q
    \end.
  Next Obligation.
    intros * Hal%RedEq_eq. iIntros "[#M T]".
    iDestruct (observe [| _ ⊧ _ |] with "M") as %?.
    iFrame "M". by rewrite (default_new_alignment_tu_ok _ _ _ _ Hal).
  Qed.

End with_cpp.

(** The deallocation functions do nothing on <<nullptr>>, so that auto proves
    <<delete nullptr>> from a single goal ([wp_delete_null_trivial_C]). *)
Section trivial_on_null.
  Context `{Σ : cpp_logic} {σ : genv} `{!allocation_alignment_support σ}.

  (** Only the selected overload needs to be present in the caller. *)
  #[local] Abbreviation TrivialOnNull nm sized aligned spec :=
    (DeleteTrivialOnNull (vm_computed_minimized source [nm] : translation_unit)
      (nm, delete_operator.mk None sized aligned) spec)
    (nm in scope cpp_name_scope, only parsing).

  #[global] Instance operator_delete_trivial_on_null :
    TrivialOnNull "operator delete(void* )" false false operator_delete.
  Proof. intros ??? _ ?. go. Qed.

  #[global] Instance operator_delete_align_trivial_on_null :
    TrivialOnNull "operator delete(void*, enum std::align_val_t)" false true operator_delete_align.
  Proof. intros ??? [al ?] ?. go. Qed.

  #[global] Instance operator_delete_size_trivial_on_null :
    TrivialOnNull "operator delete(void*, unsigned long)" true false operator_delete_size.
  Proof. intros ??? _ ?. go. Qed.

  #[global] Instance operator_delete_size_align_trivial_on_null :
    TrivialOnNull "operator delete(void*, unsigned long, enum std::align_val_t)" true true
      operator_delete_size_align.
  Proof. intros ??? [al ?] ?. go. Qed.

  #[global] Instance operator_delete_array_trivial_on_null :
    TrivialOnNull "operator delete[](void* )" false false operator_delete_array.
  Proof. intros ??? _ ?. go. Qed.

  #[global] Instance operator_delete_array_align_trivial_on_null :
    TrivialOnNull "operator delete[](void*, enum std::align_val_t)" false true operator_delete_array_align.
  Proof. intros ??? [al ?] ?. go. Qed.

  #[global] Instance operator_delete_array_size_trivial_on_null :
    TrivialOnNull "operator delete[](void*, unsigned long)" true false operator_delete_array_size.
  Proof. intros ??? _ ?. go. Qed.

  #[global] Instance operator_delete_array_size_align_trivial_on_null :
    TrivialOnNull "operator delete[](void*, unsigned long, enum std::align_val_t)" true true
      operator_delete_array_size_align.
  Proof. intros ??? [al ?] ?. go. Qed.
End trivial_on_null.

#[global] Hint Resolve token_prove_C token_prove_0_C | 100 : sl_opacity.
#[global] Hint Resolve token_prove_using_C token_prove_using_0_C | 99 : sl_opacity.
#[global] Hint Resolve token_use_non_array_C | 99 : sl_opacity.
#[global] Hint Resolve token_use_non_array_tu_C | 98 : sl_opacity.
#[global] Hint Resolve token_use_array_C | 100 : sl_opacity.
(** The alignment of a type is supported (<https://eel.is/c++draft/basic.align#4>).
    For <<new T>> with an over-aligned <<T>>, auto's new-expression hints leave
    [align_of T = Some al] in the context of the call to the allocation function,
    so this costs a lookup among the hypotheses, not a search of the
    translation unit's types. *)
#[global] Hint Extern 1 (supported_alignment ?al) =>
  match goal with
  | H : align_of ?ty = Some al |- _ => exact (supported_alignment_of_type ty al H)
  end : pure.
#[global] Hint Resolve token_default_alignment_C | 50 : sl_opacity.
#[global] Hint Resolve token_default_alignment_F : sl_opacity.
