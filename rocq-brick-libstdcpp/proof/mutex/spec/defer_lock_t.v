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

Section nrvo.
  Context `{Σ : cpp_logic, σ : genv}.

  (** The move constructor keeps the source, and the destructor only consumes
      it. Thus [go] does a copy through a temporary ([class.temporary]/3) in
      one goal. *)
  cpp.transparent_copies "std::defer_lock_t" prefix "" from source with (R).
End nrvo.
End defer_lock_t.
