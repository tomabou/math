import Rank2.OnlineInner.Outer
import Rank2.OnlineWeight.Speed

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Docket Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


abbrev Secondary := ∀ d m, 5 ≤ m → 6 ≤ d → RawSolver d m
abbrev Direct := ∀ d m, RawSolver d m
abbrev SecondaryRun (f : Secondary) (c a : ℕ) :=
  ∀ d m hm hd, EC (f d m hm hd) c a
abbrev DirectRun (f : Direct) (c a : ℕ) :=
  ∀ d m, EC (f d m) c a

def Irregular (f : Secondary) (need : Bool) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m hm hd, c*width m ^ 2 ≤ d →
    ∃ w, IrregularCorrect need (f d m hm hd) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

def Residual (f : Direct) (need : Bool) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m, c*width m ^ 2 ≤ d →
    ∃ w, ResidualCorrect need (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

noncomputable def largeCase (S : OnlineWeight.Scheme) (need : Bool)
    (hm : 5 ≤ m) (hd : 6 ≤ d) (r : RawSolver d m) :=
  large need hm hd (S.solve d (⟨0,by omega⟩ : Fin m) need) r

noncomputable def direct (S : OnlineWeight.Scheme) (need : Bool) (f : Secondary) :
    Direct := fun d m =>
  if hd : 6 ≤ d then
    if hm : 5 ≤ m then largeCase S need hm hd (f d m hm hd)
    else if hn : 0 < m then tiny hd ⟨0,hn⟩ else noWitness m
  else noWitness m

noncomputable def skip : Secondary := fun _ m _ _ => yes m

def skipEC : SecondaryRun skip permit 4 := fun _ m _ _ => yesEC m

theorem skip_rate {s : ℝ} (hs : 1 ≤ s) : Irregular skip false s := by
  obtain ⟨D,hD,hd⟩ := ((((Growth.one (id : ℕ → ℕ)).right 3).pre (by norm_num) 1).lift hs)
  refine ⟨0,D,C 2,hD,?_⟩
  intro d m _ _ _
  refine ⟨1+m*3,?_,hd m⟩
  intro K _ _ g h z a C b _ _ _ hn
  rw [eval_C]
  exact yes_ok g _ hn

theorem residual {need : Bool} {ε : ℝ} (ht : Theory) (he : 0 < ε) {f : Secondary}
    (hr : Irregular f need (Star.exponent need ε)) :
    ∃ S, Residual (direct S need f) need (Star.exponent need ε) := by
  let s := Star.exponent need ε
  have hs : 2 ≤ s := by cases need <;> simp [s,Star.exponent] <;> linarith
  obtain ⟨S,b,B,P,hB,hp⟩ := OnlineWeight.speed he need
  obtain ⟨c,D,Q,hD,hr⟩ := hr
  obtain ⟨J,hJ⟩ := Docket.bits P Q
  let I := {a : ℕ × ℕ × ℕ // (a.2.1:ℝ) ≤ B*(width a.1:ℝ)^s ∧
    (a.2.2:ℝ) ≤ D*(width a.1:ℝ)^s}
  let M := fun a : I => a.val.1
  have hw : Growth M s (fun a => a.val.2.1) := ⟨B,hB,fun a => a.property.1⟩
  have hv : Growth M s (fun a => a.val.2.2) := ⟨D,hD,fun a => a.property.2⟩
  obtain ⟨E,hE,hu⟩ := ((tiny_growth M).lift hs).add (large_growth hs hw hv)
  refine ⟨S,b+c+6,E,J,hE,?_⟩
  intro d m hd
  rw [Nat.add_mul,Nat.add_mul] at hd
  have hx : 0 < width m ^ 2 := pow_pos (by unfold width;omega) _
  have hd' : 6 ≤ d := by omega
  rw [direct,dite_eq_left hd']
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm,largeCase]
    obtain ⟨w,hq,hw⟩ := hp d m hm (by omega)
    obtain ⟨t,hr,ht'⟩ := hr d m hm hd' (by omega)
    exact ⟨_,large_ok ht hm hd' (hq ⟨0,by omega⟩) hr
      (fun h => (le_max_right ..).trans (hJ h d m)),
      le_trans (Nat.cast_le.mpr (Nat.le_add_left ..)) (hu ⟨(m,w,t),hw,ht'⟩)⟩
  rw [dite_eq_right hm]
  by_cases hn : 0 < m
  · rw [dite_eq_left hn]
    have hs' := hu ⟨(m,0,0),by simp;constructor <;> positivity⟩
    refine ⟨tinyW m,?_,le_trans (Nat.cast_le.mpr (Nat.le_add_right ..)) hs'⟩
    intro K _ _ g h z a C b hi _ _
    exact (tiny_ok hi _ hd' (by omega)).weaken le_rfl ((le_max_left ..).trans (hJ h d m))
  refine ⟨0,?_,by simp;positivity⟩
  intro K _ _ g h z a C b hi hm'
  exact (hn hm').elim

end Rank2.OnlineInner
