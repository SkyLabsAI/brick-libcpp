(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.brick.libstdcpp.allocator.spec.
Require Import skylabs.brick.libstdcpp.vector.spec.

Require Import skylabs.brick.libstdcpp.test.vector.erase_ub_cpp.

(** * The vector [erase] spec rejects the past-the-end iterator

    [erase_end] gets stuck on [1 < 1]; see erase_ub_proof.expected. *)

(* As in test_cpp_proof.v. *)
#[local] Instance SplitRecord_prod A B : SplitRecord (@prod A B) := {}.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (* [erase] takes the iterator by value, and the implementation can copy it
     ([class.temporary]/3). This instance lets [go] do the copy with the
     iterator's move constructor, in one goal. [verify[...]] minimizes the
     translation unit of each function, thus the instance is stated on a
     translation unit that has only the move constructor and the destructor
     of the iterator, and the types they need. *)
  Definition const_iter_tu : translation_unit :=
    vm_computed_minimized source
      [Nscoped (std.vector.iterator.N_base true "int" (std.allocator.T "int"))
         (Nctor [Trv_ref (std.vector.iterator.T_const "int")]);
       Nscoped (std.vector.iterator.N_base true "int" (std.allocator.T "int")) Ndtor].

  #[local] Hint Opaque _local : sl_opacity.
  #[local] Instance const_iter_nrvo_move :
    NrvoMove const_iter_tu (std.vector.iterator.T_const "int")
      "__gnu_cxx::__normal_iterator<const int*, std::vector<int, std::allocator<int>>>::__normal_iterator(__gnu_cxx::__normal_iterator<const int*, std::vector<int, std::allocator<int>>>&&)"
      (std.vector.iterator.T_const "int")
      (std.vector.iterator.iter_move_ctor true "int" (std.allocator.T "int"))
      (std.vector.iterator.iter_dtor true "int" (std.allocator.T "int"))
      (fun st : ptr * Z => std.vector.iterator.R_const "int" 1$m st.1 st.2)
      (fun st : ptr * Z => std.vector.iterator.R_const "int" 1$m st.1 st.2).
  Proof.
    split.
    - intros ρ x p [b i]. go.
    - intros [b i] addr Q. go.
  Qed.

  cpp.spec "erase_end()" from source as erase_end_spec with (\post emp).
  Lemma erase_end_ok : verify[source] erase_end_spec.
  Proof.
    verify_spec.
    go. Show. Fail Qed.
  Abort.
End with_cpp.
