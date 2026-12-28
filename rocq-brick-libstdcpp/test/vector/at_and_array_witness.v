(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
From skylabs.brick.libstdcpp Extra Dependency "cpp_environment" as cpp_environment.
Require Import skylabs.brick.libstdcpp.allocator.spec.
Require Import skylabs.brick.libstdcpp.vector.spec.

#[environment="cpp_environment"]
cpp.prog source flags "-std=c++20 -stdlib=libstdc++" prog cpp:{{
  #include <vector>

  int read_at_const(const std::vector<int>& v) {
    return v.at(1);
  }

  void write_at_mut(std::vector<int>& v, int x) {
    v.at(0) = x;
  }
}}.

Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.

  cpp.spec "read_at_const(const std::vector<int, std::allocator<int>>&)" from source as read_at_const_spec with
    (\arg{vp} "v" (Vptr vp)
     \with q st a b
     \prepost vp |-> std.vector.R_cap Tint q 2 st [a; b]
     \post[Vint b] emp).

  cpp.spec "write_at_mut(std::vector<int, std::allocator<int>>&, int)" from source as write_at_mut_spec with
    (\arg{vp} "v" (Vptr vp)
     \arg{x} "x" (Vint x)
     \with st a b
     \pre vp |-> std.vector.R_cap Tint 1$m 2 st [a; b]
     \post vp |-> std.vector.R_cap Tint 1$m 2 st [x; b]).

  Lemma read_at_const_ok : verify[source] read_at_const_spec.
  Proof.
    verify_spec; go.
  Qed.

  Lemma write_at_mut_ok : verify[source] write_at_mut_spec.
  Proof.
    verify_spec; go.
  Qed.

  Lemma spineR_buffer_array_type (vp : ptr) q size st :
    (0 < std.vector.capacity st)%Z ->
    vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size st
    |-- type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st) **
        vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size st.
  Proof.
    intros Hcap. iIntros "Hs".
    iDestruct (observe (vp |-> pureR ([| (0 < std.vector.capacity st)%Z |] -*
      type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st)))
      with "Hs") as "#Hw".
    iFrame "Hs". rewrite _at_pureR. by iApply "Hw".
  Qed.

  (** Empty vector with positive reserved capacity ([size = 0 < capacity]):
      exposes [type_ptr (Tarray Tint capacity)] across the reserved buffer
      without inferring any element ownership in the unused capacity. *)
  Lemma spineR_empty_reserved_array_type (vp : ptr) q st :
    std.vector.capacity st = 8%Z ->
    vp |-> std.vector.spineR Tint (std.allocator.T Tint) q 0 st
    |-- type_ptr (Tarray Tint 8) (std.vector.base_pointer st) **
        vp |-> std.vector.spineR Tint (std.allocator.T Tint) q 0 st.
  Proof.
    intros Hcap.
    have Hpos : (0 < std.vector.capacity st)%Z by lia.
    replace 8%N with (Z.to_N (std.vector.capacity st)) by lia.
    exact (spineR_buffer_array_type vp q 0 st Hpos).
  Qed.

  (** Non-empty vector with excess capacity ([size = 2 < capacity = 8]):
      [type_ptr] covers the full backing capacity [Tint[8]] while element
      ownership remains strictly limited to the [2] initialized elements. *)
  Lemma vector_excess_capacity_array_type (vp : ptr) q st a b :
    std.vector.capacity st = 8%Z ->
    vp |-> std.vector.R_cap Tint q 2 st [a; b]
    |-- type_ptr (Tarray Tint 8) (std.vector.base_pointer st) **
        vp |-> std.vector.R_cap Tint q 2 st [a; b].
  Proof.
    intros Hcap.
    have Hpos : (0 < std.vector.capacity st)%Z by lia.
    iIntros "Hv".
    rewrite !_at_sep.
    iDestruct "Hv" as "[Hspine Helems]".
    iDestruct (spineR_buffer_array_type vp q 2 st Hpos with "Hspine") as "[#Harr Hspine]".
    replace (Z.to_N (std.vector.capacity st)) with 8%N by lia.
    iFrame "Harr Hspine Helems".
  Qed.

  (** Zero-capacity boundary: a null backing pointer implies [capacity = 0],
      so the [0 < capacity] guard of [spineR_array_witness] is unsatisfiable. *)
  Lemma spineR_zero_capacity_guard (vp : ptr) q size cap :
    vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size
             {| std.vector.base_pointer := nullptr; std.vector.capacity := cap |}
    |-- [| cap = 0%Z /\ ~ (0 < cap)%Z |] **
        vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size
                 {| std.vector.base_pointer := nullptr; std.vector.capacity := cap |}.
  Proof.
    iIntros "Hs".
    iDestruct (observe [| cap = 0%Z |] with "Hs") as %Hcap.
    iFrame "Hs". iPureIntro. lia.
  Qed.

  (** Positive control: typeclass search finds [spineR_array_witness] for
      the default allocator [std::allocator<int>]. *)
  Succeed Example spineR_default_alloc_has_witness q size st :
    Observe (pureR ([| (0 < std.vector.capacity st)%Z |] -*
      type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st)))
      (std.vector.spineR Tint (std.allocator.T Tint) q size st) := _.

  (** Negative scope test: typeclass search fails to synthesize
      [spineR_array_witness] for an arbitrary custom allocator type. *)
  Fail Example spineR_custom_alloc_no_witness (alloc_ty : type) q size st :
    Observe (pureR ([| (0 < std.vector.capacity st)%Z |] -*
      type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st)))
      (std.vector.spineR Tint alloc_ty q size st) := _.
End with_cpp.
