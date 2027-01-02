import NR15.Root.MdThawed
import NR15.Tier.XhClean
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K H : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a b : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 

open NR53.Repair.Actual NR53.Postorder NR15.Tier.Track Finset
open NR15.Root.Mid Cut
variable {Z W : List (Fin n)} {δ χ' : Fin n → Bool} {Δ : Set (Fin n)}
  {ν : Replace.Packet F} {size : Cut.Size}

def dark (χ : Fin n → Bool) (L : Set (Fin n)) :=
  ∑ i ∈ (univ : Finset (Fin n)), if i ∈ L then if χ i then (1:ℤ) else 0 else 0

theorem dark_change (w : Z.Nodup) (h : Exactly Δ L Z)
    (d : ∀ i ∈ L, signs χ' i = onSide Δ (signs χ) i) :
    dark χ' L = dark χ L - weight (signs χ) Z := by
  have a : Z.toFinset = univ.filter (fun i => i ∈ L ∧ i ∈ Δ) := by
    ext i
    rw [List.mem_toFinset,mem_filter,and_iff_right (mem_univ _)]
    exact h i
  rw [sum_weight _ _ w,a,sum_filter,dark,dark,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ L
  · have g := d i hi
    cases h₁ : χ i <;> cases h₂ : χ' i <;> by_cases r : i ∈ Δ <;>
      simp [signs,onSide,h₁,h₂,r,hi] at g ⊢
  simp [hi]

theorem dark_mass (s : Cut.Size) (χ : Fin n → Bool) (L : Set (Fin n)) :
    (mass s χ L : ℤ) = s.1 * dark χ L + ∑ i ∈ (univ : Finset (Fin n)), if i ∈ L then (s.2.1:ℤ) else 0 := by
  rw [dark,mul_sum,← sum_add_distrib,Cut.mass,Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ L
  · cases c : χ i <;> simp [h,flavor,c]
  simp [h]

theorem signs_range (χ : Fin n → Bool) (i : Fin n) : -1 ≤ signs χ i ∧ signs χ i ≤ 1 := by
  simp only [signs]
  split <;> omega

variable [NeZero n]

def imprint (χ : Fin n → Bool) (μ : Replace.Packet F) (o : ℕ) :=
  dark χ (Old.area n μ o) - signs χ (Old.pin n μ o)

structure Match (χ : Fin n → Bool) (μ : Replace.Packet F) (o : ℕ)
    (δ : Fin n → Bool) (ν : Replace.Packet F) (k : ℕ) : Prop where
  area : Old.area n μ o = Old.area n ν k
  grade : imprint χ μ o = imprint δ ν k

theorem Match.same (χ : Fin n → Bool) (μ : Replace.Packet F) (o : ℕ) :
    Match χ μ o χ μ o := ⟨rfl,rfl⟩

theorem Match.symm (v : Match χ μ o δ ν k) : Match δ ν k χ μ o :=
  ⟨v.area.symm,v.grade.symm⟩

theorem Match.trans {ω : Replace.Packet F} (v : Match χ μ o δ ν k)
    (z : Match δ ν k χ' ω t) : Match χ μ o χ' ω t :=
  ⟨v.area.trans z.area,v.grade.trans z.grade⟩

theorem Match.drift (v : Match χ μ o δ ν k) :
    dark δ (Old.area n ν k) ≤ dark χ (Old.area n μ o) + 2 := by
  have a := v.grade
  unfold imprint at a
  have l := signs_range χ (Old.pin n μ o)
  have r := signs_range δ (Old.pin n ν k)
  omega

theorem Match.mass_le (v : Match χ μ o δ ν k) (s : Cut.Size) :
    mass s δ (Old.area n ν k) ≤ mass s χ (Old.area n μ o) + 2*s.1 := by
  have g := mul_le_mul_of_nonneg_left v.drift (show (0:ℤ) ≤ s.1 from by positivity)
  rw [mul_add,mul_comm _ (2:ℤ)] at g
  have a : (mass s δ (Old.area n ν k):ℤ) ≤ mass s χ (Old.area n μ o) + 2*(s.1:ℤ) := by
    rw [dark_mass,dark_mass,v.area]
    rw [v.area] at g
    omega
  exact_mod_cast a

theorem Match.different {o' k' : ℕ} (u : Match χ μ o δ ν k)
    (v : Match χ μ o' δ ν k') (e : Old.area n μ o = Old.area n μ o') :
    χ (Old.pin n μ o) = χ (Old.pin n μ o') ↔ δ (Old.pin n ν k) = δ (Old.pin n ν k') := by
  have a := u.grade
  have b := v.grade
  have f := u.area.symm.trans (e.trans v.area)
  simp only [imprint,e,f] at a b
  unfold signs at a b
  split at a <;> split at a <;> split at b <;> split at b <;> first | omega | grind

theorem matched (u : Old.area n μ o = Old.area n ν k)
    {i j : Fin n} (a : (μ.2.1.2 o).1 = i.val) (b : (ν.2.1.2 k).1 = j.val)
    (w : Z.Nodup) (h : Exactly Δ (Old.area n μ o) Z)
    (d : ∀ i ∈ Old.area n μ o, signs δ i = onSide Δ (signs χ) i)
    (q : signs δ j = signs χ i - weight (signs χ) Z) : Match χ μ o δ ν k := by
  have m : Old.pin n μ o = i := by simp [Old.pin,a,i.isLt]
  have l : Old.pin n ν k = j := by simp [Old.pin,b,j.isLt]
  refine ⟨u,?_⟩
  unfold imprint
  rw [m,l,← u,dark_change w h d,q]
  omega

def Shadow (χ : Fin n → Bool) (μ : Replace.Packet F) (δ : Fin n → Bool) (ν : Replace.Packet F) :=
  μ.1 = ν.1 ∧ ∀ i < μ.1, Match χ μ i δ ν i

theorem Shadow.short (v : Shadow χ μ δ ν) (s : Coat.Short χ μ) : Coat.Short δ ν := by
  intro k g l h a y
  rw [← v.1] at g h
  have w := v.2 k g
  have z := v.2 l h
  have f := w.area.trans (a.trans z.area.symm)
  exact s _ g _ h f ((w.different z f).mpr y)

theorem survey_shadow {x : Postorder.Job F} {e : Fin n ≃ Fin x.width}
    (w : Survey x e (signs χ) π K Z)
    (r : x.archive e = orderTag n μ) (t : x.next e = orderTag n ν)
    (d : ∀ o < x.count, ∀ i, (x.archive e).zone o i →
      signs δ i = onSide {i | i ∈ Z} (signs χ) i) : Shadow χ μ δ ν := by
  have l : x.count = μ.1 := congrArg Archive.count r
  have l₁ : x.count = ν.1 := congrArg Archive.count t
  refine ⟨l.symm.trans l₁,?_⟩
  intro o h
  have a : o < x.count := h.trans_eq l.symm
  obtain ⟨i,j,g⟩ := w.point a
  obtain ⟨Y,u,v,b⟩ := g.side
  have e₀ (o) (h : o < x.count) :
      (x.next e).flags o =
       ((x.session e).address o,(fun _ => 0),(x.flags o).2.2.1-x.spent o,
          (x.flags o).2.2.2.1,(x.flags o).2.2.2.2) := by
    change x.newFlags o = _
    rw [Job.newFlags,tab_in _ _ h,Job.actions,tab_in _ _ h]
    rfl
  have e₂ : ((x.next e).flags o).1 = ((x.next e).axes j).val := by
    rw [e₀ o a];exact g.selected
  have e₁ := g.pivot
  rw [r] at e₁
  rw [t] at e₂
  have ar : Old.area n μ o = Old.area n ν o := by
    have w₁ := (repriced w.readable).zones _ a
    rw [r,t] at w₁
    exact Set.ext (fun i => (w₁ i).symm)
  have m (i) : i ∈ Old.area n μ o ↔ (x.archive e).zone o i := by rw [r];rfl
  have d' (i) (y : i ∈ Old.area n μ o) := d o a i ((m i).mp y)
  have q := (d o a j ((g.area j).mpr (g.inside _ g.live))).trans b
  exact matched (i:=i) (j:=j) ar e₁ e₂ u
    (fun k => (v k).trans (and_congr_left' ((m k).trans (g.area k)).symm)) d' q

end NR15.Root.Weave
