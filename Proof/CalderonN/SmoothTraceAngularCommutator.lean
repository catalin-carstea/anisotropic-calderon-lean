module

public import Proof.CalderonN.SmoothTraceAngularOrder
public import Proof.CalderonN.SmoothTraceDegreeSpectral

import Proof.CalderonN.SmoothTraceRotationGraph
import Mathlib.Tactic

/-! First-order generators on the common smooth trace space, and the
product estimates that preserve one commutator order of cancellation. -/

public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CalderonN

section
variable {R : Type*} [Ring R]

theorem operator_comm_mul_right (A B C : R) :
    A*(B*C)-(B*C)*A = (A*B-B*A)*C+B*(A*C-C*A) := by noncomm_ring

end

variable {dim : ℕ} [NeZero dim] [Nontrivial (Fin dim)]

theorem smoothTraceDegree_angularBound (hn : 3 ≤ dim)
    (B : Module.End ℝ (SmoothSphereTrace dim)) (hSym : SmoothTraceAdjoint hn B B)
    (hFin : ∀ f, B (finiteHarmonicSmoothTraceL f) = finiteHarmonicSmoothTraceL (finiteHarmonicDegreeL f)) :
    SmoothTraceAngularBound hn 1 1 B := by
  intro i j hij u
  have he : traceOrderExponent i+1 = traceOrderExponent j := by
    unfold traceOrderExponent
    have h : (j.val:ℝ) = (i.val:ℝ)+1 := by exact_mod_cast hij
    linarith
  have hb : traceOrderExponent i+1 ≤ 2 := he.symm ▸ traceOrderExponent_le j
  have h := norm_smoothTraceDegree_le hSym hFin (traceOrderExponent i) hb u
  rw [smoothSphereTraceSobolev_order_eq hn he hb (traceOrderExponent_le j)] at h
  simpa only [traceOrderNorm,one_mul] using h

theorem smoothTraceRotation_angularBound (hn : 3 ≤ dim) (i j : Fin dim) :
    SmoothTraceAngularBound hn 1 (2*(dim:ℝ)) (smoothSphereTraceRotation i j) := by
  intro a b hab u
  have he : traceOrderExponent a+1 = traceOrderExponent b := by
    unfold traceOrderExponent
    have h : (b.val:ℝ) = (a.val:ℝ)+1 := by exact_mod_cast hab
    linarith
  have hb : traceOrderExponent a+1 ≤ 2 := he.symm ▸ traceOrderExponent_le b
  have h := norm_smoothSphereTraceRotation_le hn (traceOrderExponent a) hb i j u
  rw [smoothSphereTraceSobolev_order_eq hn he hb (traceOrderExponent_le b)] at h
  exact h

namespace SmoothTraceAngularBound

variable {hn : 3 ≤ dim}
variable {A B C : Module.End ℝ (SmoothSphereTrace dim)}
variable {a b c k l : ℕ} {U V X Y : ℝ}

theorem comm_mul_right
    (hB : SmoothTraceAngularBound hn b U B) (hC : SmoothTraceAngularBound hn c V C)
    (hAB : SmoothTraceAngularBound hn k X (A*B-B*A)) (hAC : SmoothTraceAngularBound hn l Y (A*C-C*A))
    (hOrd : k+c = b+l) (hX : 0 ≤ X) (hU : 0 ≤ U) :
    SmoothTraceAngularBound hn (k+c) (X*V+U*Y) (A*(B*C)-(B*C)*A) := by
  rw [operator_comm_mul_right A B C]
  have h1 := hAB.mul hC hX
  have h2 := hB.mul hAC hU
  rw [← hOrd] at h2
  exact h1.add h2

end SmoothTraceAngularBound

end CalderonN
