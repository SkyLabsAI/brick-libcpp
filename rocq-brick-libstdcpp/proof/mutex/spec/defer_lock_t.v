Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.brick.libstdcpp.mutex.inc_mutex_cpp.

Module defer_lock_t.
Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.

  Parameter R : forall {σ : genv}, cQp.t -> Rep.
  #[only(cfracsplittable, type_ptr="std::defer_lock_t")] derive R.

  Section with_RepFor.
    Import rep.RepFor.
    Import RepScheme.

    #[global] Instance repfor `{Σ : cpp_logic} {σ : genv} :
      rep.RepFor.C "std::defer_lock_t" [ArgType.CFrac] R := {}.
  End with_RepFor.

  cpp.spec "std::defer_lock_t::defer_lock_t(const std::defer_lock_t&)" as defer_lock_copy_ctor_spec from source with (
    \this this
    \arg{other} "other" (Vptr other)
    \prepost{q} other |-> R q
    \post this |-> R 1$m
  ).
  (** The implementation can copy a <<std::defer_lock_t>> that is passed or
      returned by value with this constructor ([class.temporary]/3). *)
  cpp.spec "std::defer_lock_t::defer_lock_t(std::defer_lock_t&&)" as defer_lock_move_ctor_spec from source with (
    \this this
    \arg{other} "" (Vptr other)
    \prepost{q} other |-> R q
    \post this |-> R 1$m
  ).
  cpp.spec "std::defer_lock_t::~defer_lock_t()" as defer_lock_dtor_spec from source with (
    \this this
    \pre this |-> R 1$m
    \post emp
  ).
End with_cpp.

(** The [NrvoMove] instance must be stated on a translation unit that is a
    part of each client translation unit. [verify[...]] minimizes the
    translation unit of the client: it keeps only the symbols that the
    function uses and the types they need. Thus the instance is stated on
    [tu], which has only the move constructor and the destructor of
    <<std::defer_lock_t>>, and the types they need. *)
Definition tu : translation_unit :=
  vm_computed_minimized source
    ["std::defer_lock_t::defer_lock_t(std::defer_lock_t&&)";
     "std::defer_lock_t::~defer_lock_t()"]%cpp_name.

Section nrvo.
  Context `{Σ : cpp_logic, σ : genv}.

  #[local] Hint Opaque _local : sl_opacity.

  (** The move constructor keeps the source, and the destructor only consumes
      it. Thus [go] does a copy through a temporary ([class.temporary]/3) in
      one goal. *)
  #[global] Instance nrvo_move :
    NrvoMove tu "std::defer_lock_t"
      "std::defer_lock_t::defer_lock_t(std::defer_lock_t&&)" "std::defer_lock_t"
      defer_lock_move_ctor_spec defer_lock_dtor_spec
      (fun _ : unit => R 1$m) (fun _ : unit => R 1$m).
  Proof.
    split; [intros; go|].
    intros v addr Q; iIntros "(#D & #M & R)".
    iDestruct (observe [| tu ⊧ σ |] with "M") as "%".
    rewrite -(interp_elim_delete _ None); iStopProof; go.
  Qed.
End nrvo.
End defer_lock_t.
