import NR15.Root.Full

/-! The same primitive computations implement a full materialization.
The displayed columns can be given by an arbitrary list of black IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
variable {F X : Type} [Field F] [DecidableEq F] {ε : ℝ}
  {I : Type*} {R G W n m : I → ℕ} {q p T : I → ℝ}
  {input : I → X} {a : I → Grid F} {u v : I → Mem ℕ}

def refresh (n m w : ℕ) (A : Grid F) (ids cols : Mem ℕ) :=
  let v := FactorCode.build n w A ids
  Query.read n m w A v.2.1 v.2.2 (tab 0 n id) cols

theorem full_shape (e : 0 < ε)
    (j : ∀ i, Full (R i) (G i) (W i) (q i) (p i))
    (z : ∀ i, fee .factor (R i) (G i) (n i) (R i) (p i) ε ≤ T i)
    (small : ∀ i, m i ≤ R i) :
    let one := fun _ : I => (1:ℝ)
    let per := fun i => single (R i) (level (R i) (G i)) (p i) ε
    Bands.Shape R n m W R one one q per T 1 ε ∧ Bands.Shape R n W W R one q q per T 1 ε := by
  have r : Rect.Side R R (fun _ => 1) 1 :=
    ⟨fun _ => zero_le_one,fun _ => by simp,fun _ => by simp⟩
  have s : Rect.Side R m (fun _ => 1) 1 :=
    ⟨r.pos,r.small,fun i => by simpa using small i⟩
  have t : Rect.Side R W q 1 := ⟨fun i => (j i).range.1,fun i => by
    simpa using (j i).range.2.1,fun i => (j i).range.2.2⟩
  have pos (i) : 0 < R i := Nat.zero_lt_one.trans (j i).pos
  have h (i) := (j i).scale e (n i)
  refine ⟨⟨e,pos,pos,r,s,t,?_,fun i => (h i).1,z⟩,⟨e,pos,pos,r,t,t,?_,fun i => (h i).1,z⟩⟩
  · intro i
    exact (Real.rpow_le_rpow_of_exponent_le (radix (j i).pos).le
      (add_le_add_left (j i).price_bound ε)).trans (h i).2.2.1
  · intro i
    exact (Real.rpow_le_rpow_of_exponent_le (radix (j i).pos).le
      (add_le_add_left (j i).factor_bound ε)).trans (h i).2.2.1

theorem paid_refresh (e : 0 < ε)
    (j : ∀ i, Full (R i) (G i) (W i) (q i) (p i))
    (z : ∀ i, fee .factor (R i) (G i) (n i) (R i) (p i) ε ≤ T i)
    (small : ∀ i, m i ≤ R i) (fit : ∀ i, W i ≤ n i)
    (hr : Paid F input R T) (hn : Paid F input n T) (hm : Paid F input m T)
    (hq : Paid F input W T) (ha : Paid F input a T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => refresh (n i) (m i) (W i) (a i) (u i) (v i)) T := by
  obtain ⟨x,y⟩ := full_shape e j z small
  have square (i) := ((j i).scale e (n i)).2.2.2.trans
    (((j i).scale e (n i)).2.1.trans (z i))
  have g := FactorCode.pay_tall y (fun i => (j i).nonempty) fit square hr hn hq hr ha hu
  have args := Fixed.var (F := F) (X := ℕ)
  have ids : Paid F input (fun i => tab 0 (n i) id) T :=
    hn.seq (args.payTab (.num 0) Fixed.right _ x.budget (fun i => (x.areas.1 i).1))
  exact Query.pay_tall x hr hn hr hm hq ha g.snd.fst g.snd.snd ids hv

end NR15.Root.Short
