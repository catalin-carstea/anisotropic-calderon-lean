module

public import Proof.AnisotropicCalderonN.BallData

/- The preconnectedness lemma is adopted from Proof/CalderonPatch/ConnectedInterior.lean
   at a4ac2651. The annulus and puncture arguments adapt the Euclidean radial
   and local-connectedness proofs in Proof/CalderonPatch/PuncturedInterior.lean. -/

public section

open Filter Metric Set
open scoped Topology

namespace OAI.AnisotropicCalderonN

/-- A dense subset is preconnected if its intersections with suitable
neighborhoods of every point of the ambient connected set are preconnected. -/
theorem isPreconnected_of_dense_local_intersections
    {M : Type*} [TopologicalSpace M] {U S : Set M} (hU : IsPreconnected U)
    (hSU : S ⊆ U) (hDense : U ⊆ closure S)
    (hlocal : ∀ p ∈ U, ∃ V ∈ 𝓝 p, IsPreconnected (V ∩ S)) : IsPreconnected S := by
  refine isPreconnected_iff_subset_of_disjoint.mpr fun A B hA hB hAB hdis => ?_
  let O₁ := (closure (S ∩ B))ᶜ
  let O₂ := (closure (S ∩ A))ᶜ
  have hcover : U ⊆ O₁ ∪ O₂ := by
    intro p hp
    obtain ⟨V, hV, hConn⟩ := hlocal p hp
    have hVAB : V ∩ S ⊆ A ∪ B := inter_subset_right.trans hAB
    have hVdis : (V ∩ S) ∩ (A ∩ B) = ∅ := by grind
    rcases (isPreconnected_iff_subset_of_disjoint.mp hConn) A B hA hB hVAB hVdis with h | h
    · left
      intro hc
      obtain ⟨x, hxV, hxS, hxB⟩ := mem_closure_iff_nhds.mp hc V hV
      have hh : x ∈ S ∩ (A ∩ B) := ⟨hxS, h ⟨hxV, hxS⟩, hxB⟩
      rwa [hdis] at hh
    · right
      intro hc
      obtain ⟨x, hxV, hxS, hxA⟩ := mem_closure_iff_nhds.mp hc V hV
      have hh : x ∈ S ∩ (A ∩ B) := ⟨hxS, hxA, h ⟨hxV, hxS⟩⟩
      rwa [hdis] at hh
  have hDisjO : U ∩ (O₁ ∩ O₂) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hsub : S ⊆ (S ∩ A) ∪ (S ∩ B) := by grind
    have hc := closure_mono hsub (hDense hx.1)
    rw [closure_union] at hc
    exact hc.elim hx.2.2 hx.2.1
  rcases (isPreconnected_iff_subset_of_disjoint.mp hU) O₁ O₂
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hcover hDisjO with h | h
  · left
    intro x hx
    rcases hAB hx with hA | hxB
    · exact hA
    · exact False.elim ((h (hSU hx)) (subset_closure ⟨hx, hxB⟩))
  · right
    intro x hx
    rcases hAB hx with hxA | hB
    · exact False.elim ((h (hSU hx)) (subset_closure ⟨hx, hxA⟩))
    · exact hB

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concentric open annuli are connected in real dimension at least two.
The inner radius can be zero, giving the punctured ball. -/
theorem isConnected_concentricAnnulus (hRank : 1 < Module.rank ℝ E)
    (c : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected (ball c b \ closedBall c a) := by
  let A := Ioo a b ×ˢ sphere (0 : E) 1
  let F (z : ℝ × E) := c + z.1 • z.2
  have hA : IsConnected A := (isConnected_Ioo hab).prod (isConnected_sphere hRank 0 zero_le_one)
  have hF : Continuous F := continuous_const.add (continuous_fst.smul continuous_snd)
  have hImage : F '' A = ball c b \ closedBall c a := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hdist : dist (F (t, v)) c = t := by
        rw [dist_eq_norm]
        change ‖c + t • v - c‖ = t
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans_lt ht.1),
          mem_sphere_zero_iff_norm.mp hv, mul_one]
      exact ⟨mem_ball.mpr (by rw [hdist]; exact ht.2), fun hx =>
        (not_le_of_gt ht.1) (by simpa only [hdist] using mem_closedBall.mp hx)⟩
    · rintro ⟨hx, hxnot⟩
      let t := ‖x - c‖
      have ht : a < t := lt_of_not_ge fun h => hxnot (mem_closedBall.mpr (by
        simpa only [dist_eq_norm] using h))
      have htpos := ha.trans_lt ht
      let v := t⁻¹ • (x - c)
      have hv : v ∈ sphere (0 : E) 1 := by
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htpos.le)]
        exact inv_mul_cancel₀ htpos.ne'
      refine ⟨(t, v), ⟨⟨ht, by simpa only [mem_ball, dist_eq_norm] using hx⟩, hv⟩, ?_⟩
      change c + t • (t⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul, add_comm, sub_add_cancel]
  rw [← hImage]
  exact hA.image F hF.continuousOn

theorem isConnected_open_sdiff_singleton (hRank : 1 < Module.rank ℝ E)
    {U : Set E} (hU : IsOpen U) (hConn : IsConnected U) (p : E) :
    IsConnected (U \ {p}) := by
  let S := U \ {p}
  have hPuncture {r : ℝ} (hr : 0 < r) : IsConnected (ball p r \ {p}) := by
    simpa only [closedBall_zero] using isConnected_concentricAnnulus hRank p (le_refl 0) hr
  have hDense : U ⊆ closure S := by
    intro x hx
    by_cases he : x = p
    · subst x
      apply mem_closure_iff_nhds.mpr
      intro V hV
      obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hU.mem_nhds hx))
      obtain ⟨y, hy, hyn⟩ := (hPuncture hr).nonempty
      exact ⟨y, (hSub hy).1, (hSub hy).2, hyn⟩
    · exact subset_closure ⟨hx, fun hp => he (mem_singleton_iff.mp hp)⟩
  obtain ⟨x, hx⟩ := hConn.nonempty
  refine ⟨closure_nonempty_iff.mp ⟨x, hDense hx⟩,
    isPreconnected_of_dense_local_intersections hConn.isPreconnected sdiff_subset hDense ?_⟩
  intro y hy
  by_cases he : y = p
  · subst y
    obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
    refine ⟨ball p r, ball_mem_nhds _ hr, ?_⟩
    have hEq : ball p r ∩ S = ball p r \ {p} := by grind
    rw [hEq]
    exact (hPuncture hr).isPreconnected
  · have hyS : y ∈ S := ⟨hy, fun hp => he (mem_singleton_iff.mp hp)⟩
    obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp ((hU.sdiff isClosed_singleton).mem_nhds hyS)
    exact ⟨ball y r, ball_mem_nhds _ hr,
      by rw [inter_eq_left.mpr hSub]; exact (Metric.isConnected_ball hr).isPreconnected⟩

end NormedSpace

theorem rank_rn_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < Module.rank ℝ (Rn n) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < n from hn)

theorem isOpen_exteriorAnnulus (n : ℕ) : IsOpen (exteriorAnnulus n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isConnected_exteriorAnnulus {n : ℕ} (hn : 2 ≤ n) :
    IsConnected (exteriorAnnulus n) := by
  have hEq : exteriorAnnulus n = ball 0 2 \ closedBall 0 1 := by
    ext x
    simp only [exteriorAnnulus, mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le, and_comm]
  rw [hEq]
  exact isConnected_concentricAnnulus (rank_rn_one_lt hn) 0 zero_le_one one_lt_two

/-- The open interior of the fixed support shell on which all smooth
compactly supported test functions are selectable source labels. -/
@[expose] def sourceOpen (n : ℕ) : Set (Rn n) :=
  {x | (4 : ℝ) / 3 < ‖x‖ ∧ ‖x‖ < 5 / 3}

theorem isOpen_sourceOpen (n : ℕ) : IsOpen (sourceOpen n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem sourceOpen_subset_shell (n : ℕ) : sourceOpen n ⊆ sourceShell n :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem isConnected_sourceOpen {n : ℕ} (hn : 2 ≤ n) : IsConnected (sourceOpen n) := by
  have hEq : sourceOpen n = ball 0 (5 / 3) \ closedBall 0 (4 / 3) := by
    ext x
    simp only [sourceOpen, mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le, and_comm]
  rw [hEq]
  exact isConnected_concentricAnnulus (rank_rn_one_lt hn) 0 (by norm_num) (by norm_num)

end OAI.AnisotropicCalderonN

