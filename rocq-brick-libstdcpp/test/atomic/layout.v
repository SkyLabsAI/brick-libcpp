(* Copyright (C) 2026 SkyLabs AI, Inc. *)
Require Import skylabs.auto.cpp.proof.
Require skylabs.brick.libstdcpp.atomic.inc_int_cpp.

(** The atomic and mutex hints normalize pointers between [atomic<int>] and
    its base. Only those layouts need to be shared by the verified functions. *)
Definition atomic_int_layout : translation_unit :=
  vm_computed_minimized inc_int_cpp.source ["std::atomic<int>"%cpp_name].

Lemma atomic_int_models `{Σ : cpp_logic, σ : genv} tu (Hle : ModuleLe atomic_int_layout tu) :
  denoteModule tu ⊢ [| atomic_int_layout ⊧ σ |].
Proof.
  rewrite (denoteModule_weaken _ _ _ (is_module_le Hle)).
  exact (observe_elim_only_provable _ _).
Qed.
