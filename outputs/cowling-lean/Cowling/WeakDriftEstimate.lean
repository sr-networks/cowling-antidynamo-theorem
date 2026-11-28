module

public import Cowling.WeakTransportBarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- This constant absorbs the unrestricted meridional drift into the Dirichlet
energy and a multiple of the positive-part pivot energy on the conductor. -/
def poloidalTransportCost (a L R : ℝ) := 3*(L*(1+R))^2/a

theorem poloidal_drift_young {a L R r w b v : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 < r) (hrR : r ≤ R)
    (hw : w ∈ Icc (0:ℝ) 1) (hb : |b| ≤ L) (hv : |v| ≤ L) (x y z : ℝ) :
    -w^2*z*(v*y+b*r*(x+z)) ≤ a*((x^2+y^2+z^2)/r)+poloidalTransportCost a L R*(w^2*r*z^2) := by
  let K := L*(1+R)
  have hR := hr.le.trans hrR
  have hk : 0 ≤ K := mul_nonneg hL (by linarith)
  have hvK : |v| ≤ K := hv.trans (by dsimp [K]; nlinarith only [mul_nonneg hL hR])
  have hbK : |b*r| ≤ K := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul hb (by linarith : r ≤ 1+R) hr.le hL
  have hmag : |v*y+b*r*(x+z)| ≤ K*(|x|+|y|+|z|) := by
    calc
      _ ≤ |v*y|+|b*r*(x+z)| := abs_add_le ..
      _ ≤ K*|y|+K*(|x|+|z|) := by
        rw [abs_mul,abs_mul (b*r)]
        exact add_le_add (mul_le_mul_of_nonneg_right hvK (abs_nonneg _))
          (mul_le_mul hbK (abs_add_le ..) (abs_nonneg _) hk)
      _ = _ := by ring
  have hw₂ : w^2 ≤ w := by nlinarith only [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
  have hterm (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
      K*w*Y*X ≤ a*X^2/r+(K^2/a)*r*w^2*Y^2 := by
    field_simp [ha,hr]
    nlinarith only [sq_nonneg (a*X-r*K*w*Y),mul_nonneg (mul_nonneg ha.le hX)
      (mul_nonneg (mul_nonneg (mul_nonneg hr.le hk) hw.1) hY)]
  have hx := hterm |x| |z| (abs_nonneg _) (abs_nonneg _)
  have hy := hterm |y| |z| (abs_nonneg _) (abs_nonneg _)
  have hz := hterm |z| |z| (abs_nonneg _) (abs_nonneg _)
  simp only [sq_abs] at hx hy hz
  calc
    _ ≤ |w^2*z*(v*y+b*r*(x+z))| := by rw [neg_mul,neg_mul]; exact neg_le_abs _
    _ ≤ w*|z| * (K*(|x|+|y|+|z|)) := by
      rw [abs_mul,abs_mul (w^2),abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hw₂ (abs_nonneg _)) hmag (abs_nonneg _) (mul_nonneg hw.1 (abs_nonneg _))
    _ ≤ _ := by unfold poloidalTransportCost; change _ ≤ a*((x^2+y^2+z^2)/r)+(3*K^2/a)*(w^2*r*z^2)
                convert add_le_add (add_le_add hx hy) hz using 1 <;> ring

/-- The fixed barrier absorbs the most adverse signs of the radial and vertical
velocity pointwise, including the radial zero-order term. -/
theorem poloidal_barrier_drift_le {L r w b v rate h₀ h₁ h₂ : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hw : w ∈ Icc (0:ℝ) 1) (hb : |b| ≤ L) (hv : |v| ≤ L) (ht : 0 ≤ rate) (hH : 0 ≤ h₂) :
    w^2*(rate*r*h₂-v*h₁-b*r*(h₀+h₂)) ≤ rate*r*h₂+L*(r*|h₀+h₂|+|h₁|) := by
  have hvabs := (neg_le_abs (v*h₁)).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))
  have h₂' := (neg_le_abs (b*(h₀+h₂))).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have hres : rate*r*h₂-v*h₁-b*r*(h₀+h₂) ≤ rate*r*h₂+L*(r*|h₀+h₂|+|h₁|) := by
    nlinarith only [hvabs,mul_le_mul_of_nonneg_left h₂' hr]
  apply (mul_le_mul_of_nonneg_left hres (sq_nonneg _)).trans
  exact mul_le_of_le_one_left (by positivity) ((sq_le_one_iff₀ hw.1).mpr hw.2)

/-- Multiplication by the positive excess makes its jet agree with the original
difference on its positive set. This identity also holds on the zero level. -/
theorem positive_poloidal_drift_split (u H : PoloidalJet) (s m : ℝ) :
    let p := positivePoloidalJet (s • u-m • H)
    ∀ᵐ y ∂volume.restrict meridianHalf, 0 ≤ p 2 y ∧
      ∀ i, p 2 y*(s*u i y) = p 2 y*(p i y+m*H i y) := by
  let z := s • u-m • H
  let p := positivePoloidalJet z
  have hz i : z i =ᵐ[volume.restrict meridianHalf] fun y => s*u i y-m*H i y := by
    filter_upwards [Lp.coeFn_sub (s • u i) (m • H i),Lp.coeFn_smul s (u i),Lp.coeFn_smul m (H i)] with y hy h₁ h₂
    change (s • u i-m • H i) y = _
    rw [hy,Pi.sub_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hz,ae_all_iff.mpr (positivePoloidalJet_ae z),ae_restrict_mem isOpen_meridianHalf.measurableSet]
    with y hv hp hy
  change 0 ≤ p 2 y ∧ _
  by_cases h : 0 < poloidalValue z y
  · have he i : p i y = z i y := by simpa only [positiveIndicator,ite_eq_left h,one_mul] using hp i
    have hs := Real.sqrt_pos.mpr (show 0 < y.1 from hy)
    refine ⟨(he 2).symm ▸ (pos_of_mul_pos_right h hs.le).le,fun i => ?_⟩
    change p 2 y*(s*u i y) = p 2 y*(p i y+m*H i y)
    rw [he i,hv]; ring
  · have he : p 2 y = 0 := by simpa only [positiveIndicator,ite_eq_right h,zero_mul] using hp 2
    change 0 ≤ p 2 y ∧ ∀ i, p 2 y*_ = p 2 y*_
    simp [he]

/-- On the support of the positive test the signed velocity term splits into
the excess and the barrier. The estimate applies to both signs of the field. -/
theorem poloidal_excess_transport {a L R r w b v rate m s : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 < r) (hrR : r ≤ R) (hw : w ∈ Icc (0:ℝ) 1)
    (hb : |b| ≤ L) (hv : |v| ≤ L) (ht : 0 ≤ rate) (hm : 0 ≤ m)
    (U H p : Fin 3 → ℝ) (hH : 0 ≤ H 2) (hp : 0 ≤ p 2)
    (hs : ∀ i, p 2*(s*U i) = p 2*(p i+m*H i)) :
    -w^2*p 2*(v*(s*U 1)+b*r*(s*U 0+s*U 2))+rate*m*w^2*r*p 2*H 2 ≤
      a*((p 0^2+p 1^2+p 2^2)/r)+m*p 2*(rate*r*H 2+L*(r*|H 0+H 2|+|H 1|))+
      poloidalTransportCost a L R*(w^2*r*p 2^2) := by
  have he := poloidal_drift_young ha hL hr hrR hw hb hv (p 0) (p 1) (p 2)
  have hbar := mul_le_mul_of_nonneg_left (poloidal_barrier_drift_le hL hr.le hw hb hv ht hH
    (h₀ := H 0) (h₁ := H 1)) (mul_nonneg hm hp)
  have hid : -w^2*p 2*(v*(s*U 1)+b*r*(s*U 0+s*U 2))+rate*m*w^2*r*p 2*H 2 =
      -w^2*p 2*(v*p 1+b*r*(p 0+p 2))+m*p 2*(w^2*(rate*r*H 2-v*H 1-b*r*(H 0+H 2))) := by
    linear_combination -(w^2*b*r)*(hs 0) - (w^2*v)*(hs 1) - (w^2*b*r)*(hs 2)
  rw [hid]
  linarith only [he,hbar]

end Cowling.Weak
