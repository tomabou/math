import Rank2.Large.Order
import Rank2.Large.Absolute

/-! One uniform alignment call produces a common point for every denominator. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Meeting
abbrev Input (m : ℕ) (I J J' : Type) := Both (Point m) (Requests.Input m I J J')
abbrev In (d m : ℕ) (I J J' : Type) := Both (Point d) (Input m I J J')
abbrev Bank (m r : ℕ) := Table (Fin (Fintype.card (Checks r))) (Merge.Base m 2)

def work (m r w : ℕ) :=
  Fintype.card (Checks r) * (Requests.work m w + Absolute.work m + 2) + r^8067

def peak (m r N H G b : ℕ) (Z : ℕ[X]) :=
  let h := Absolute.bound (roof N H G b 43)
  h + Z.eval (b+h+m+r^33)

def flatten (k : Scheme N w H G) (a : Named m r) (I J J' : Type) [Fintype I] [Online.Address I] [Fintype J'] [Online.Address J'] :
    Code (Input m I J J') (Bank m r) :=
  .tab fun i => Absolute.applyAt a.W
    (Requests.request k a I J J' ((Online.Numbered.ordinal (Checks r)).symm i))

def meet (u : Resources d m r G R Z) (a : Named m r) (I J J' : Type)
    [Fintype I] [Online.Address I] [Fintype J'] [Online.Address J'] : Code (In d m I J J') (Point m) :=
  (Code.pair .fst (.seq .snd (flatten u.full a I J J'))).seq
    (u.shared.align m (Fintype.card (Checks r)))

omit [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] [Online.Address J] in
theorem flatten_ok (k : Scheme N w H G) (ha : a.Valid D.L S)
    (hd : D.Small g b) (ht : T.Small g b) (ht₀ : Stage.Bounded g b t)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J' ≤ N) (hm : Fintype.card (Line m) ≤ N)
    (hb : 2 ≤ b) (hx : Stage.Bounded g b x) (hr : gained T x r) (hw : Within a.W x) :
    let h := Absolute.bound (roof N H G b 43)
    ∃ A : Bank m r K, (∀ i, Merge.Bounded g h (A i)) ∧
      (∀ y, (∀ i, Merge.Legal (A i) y) → Joint D T a (changeAt a.W t y)) ∧
      Meets ((flatten k a I J J').run (height g) (t,D.data,T.data,x)) A
        (Fintype.card (Checks r) * (Requests.work m w + Absolute.work m + 2)) h := by
  obtain ⟨e,Q,Y,hQ,hY,hy⟩ := Requests.result k ha hd ht hi hj hm hb hx hr.1
  let f := Online.Numbered.ordinal (Checks r)
  let A := fun i => translate a.W t (tests D T x Q a Y (f.symm i))
  have ht' : Stage.Bounded g (roof N H G b 43) t :=
    fun j => (ht₀ j).trans (roof_mono N H G b (Nat.zero_le 43))
  have hh := fun i => Absolute.at_ok (hy (f.symm i)) ht' a.W
  refine ⟨A,fun i => (hh i).1,?_,(Code.tab_meets (fun i => (hh i).2)).weaken
      (by rw [Fintype.card_fin]) le_rfl⟩
  intro y hy'
  exact joint hr hw hQ hY fun i => by simpa only [A,f.symm_apply_apply] using hy' (f i)

omit [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] [Online.Address J] in
theorem meet_ok (u : Resources d m r G R Z) (ha : a.Valid D.L S)
    (hd : D.Small g b) (ht : T.Small g b) (ht₀ : Stage.Bounded g b t)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J' ≤ 4*width m)
    (hb : 2 ≤ b) (hz : Stage.Alphabet g b z)
    (hx : Stage.Bounded g b x) (hr : gained T x r) (hw : Within a.W x) :
    ∃ y, (∀ i, y i ∈ Set.range z) ∧ Joint D T a (changeAt a.W t y) ∧
      Meets ((meet u a I J J').run (height g) (z,t,D.data,T.data,x)) y (work m r (r^7205))
        (peak m r (r^3201) (r^3202) (G*(4*r^3201)) b Z) := by
  obtain ⟨A,hA,hJ,hF⟩ := flatten_ok u.full ha hd ht ht₀
    (u.core.terminal hi) (u.core.terminal hj) u.core.slots hb hx hr hw
  have hs := checks_size u.core.large
  obtain ⟨y,hy,hz',he⟩ := u.shared.valid m _ u.core.length hs K g _ _ z A hz hA
  let ξ : In d m I J J' K := (z,t,D.data,T.data,x)
  have h₁ : Meets ((Code.fst : Code (In d m I J J') _).run (height g) ξ) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (In d m I J J') _).run (height g) ξ) (t,D.data,T.data,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨y,hz',hJ _ he,(Code.seq_meets (pair_meets h₁ (Code.seq_meets h₂ hF)) hy).weaken
    (by unfold work;omega) ?_⟩
  unfold peak
  dsimp only
  have hp : Fintype.card (Checks r) ≤ r^33 := le_trans (Nat.le_add_left ..) hs
  simp only [Nat.zero_max]
  exact max_le (Nat.le_add_right ..)
    ((eval_mono Z (Nat.add_le_add_left hp _)).trans (Nat.le_add_left ..))

end Meeting
end Rank2.Large.Batch
