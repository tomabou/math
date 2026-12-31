import Rank2.Internal.Desk

/-! One call to simultaneous polynomial avoidance per jump.
The dynamical update receives an absolute value from the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Radar

variable {m w h d b w' : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {A C : Mid m K} {u c : Fin m → K}
    {k r : Fin m} {T : Ticket m} {f : Parents m}
    {J : Desk D m} {P : Code D (Plan.WireP m)} {Z : Code D (Point d)} {z : Fin d → K}
    {F : Fast.Avoid d (size m) degree} {H : Polynomial ℕ}

def base (i : Option Bool) := (raw i).vector (degree+1)
def probe (i : Flash.Mark) := (Flash.mark i).vector (degree+1)
def baseCap := Finset.univ.sup fun i => cap (base i)
def probeCap := Finset.univ.sup fun i => cap (probe i)
def fee (w : ℕ) := max (rawW w + baseCap) (inpW w + probeCap)
def high (h : ℕ) :=
  max (max h (baseCap*(h+1))) (max (inpH h) (probeCap*(inpH h+1)))

def one (J : Desk D m) (P : Code D (Plan.WireP m)) : Sample m → Code D (Point (degree+1))
  | .inl (d,i) => .seq (input J (Plan.fiveAt P J.r d)) (probe i)
  | .inr i => .seq (rawInput J) (base i)

theorem one_ok (hj : Ready g J X A C k r u c w h) (hp : Peek g P X (Plan.pack k T f))
    (e : Sample m) :
    Cost g (one J P e) X (tests A C k r (u r) (c r) T f e) (fee w) (high h) := by
  rcases e with ⟨a,i⟩|i
  · have hh := hj.input_ok (Plan.fiveAt_ok hp hj.pivot a) (by rfl)
    have hi : cap (probe i) ≤ probeCap :=
      Finset.le_sup (f := fun i => cap (probe i)) (Finset.mem_univ i)
    exact (hh.fixed (probe i)).weaken
      ((Nat.add_le_add_left hi _).trans (le_max_right ..))
      ((max_le_max le_rfl (Nat.mul_le_mul_right _ hi)).trans (le_max_right ..))
  · have hi : cap (base i) ≤ baseCap :=
      Finset.le_sup (f := fun i => cap (base i)) (Finset.mem_univ i)
    exact (hj.raw_ok.fixed (base i)).weaken
      ((Nat.add_le_add_left hi _).trans (le_max_left ..))
      ((max_le_max le_rfl (Nat.mul_le_mul_right _ hi)).trans (le_max_left ..))

def idx (m : ℕ) : Fin (size m) ≃ Sample m := (Online.Numbered.code (I := Sample m)).symm

def choose (J : Desk D m) (P : Code D (Plan.WireP m)) (Z : Code D (Point d))
    (F : Fast.Avoid d (size m) degree) : Code D Scalar :=
  .seq (.pair Z (.tab fun i => one J P (idx m i))) F

def time (m w w' : ℕ) := size m * (fee w+2) + w'
def peak (m b h : ℕ) (H : Polynomial ℕ) :=
  max (max b (high h)) (H.eval (b+size m+high h))

theorem choose_ok (hj : Ready g J X A C k r u c w h) (hp : Peek g P X (Plan.pack k T f))
    (hz : Cost g Z X z 0 b) (ha : Stage.Alphabet g b z) (hf : Fast.Avoids F w' H) :
    ∃ t, Passed A C k r (u r) (c r) T f t ∧ height g t ≤ b ∧
      Cost g (choose J P Z F) X t (time m w w') (peak m b h H) := by
  let L := fun i => tests A C k r (u r) (c r) T f (idx m i)
  have hp' := Cost.table (p := fun i => one J P (idx m i))
    (v := L) (fun i => one_ok hj hp (idx m i))
  rw [Fintype.card_fin] at hp'
  obtain ⟨t,ht,⟨i,hi⟩,he⟩ := hf K g b (high h) z L ha hp'.low
  have hb : height g t ≤ b := by rw [← hi]; exact ha.2 _
  have hc : Cost g F (z,L) t w' (peak m b h H) :=
    ⟨ht.weaken le_rfl (le_max_right ..),hb.trans ((le_max_left ..).trans (le_max_left ..))⟩
  refine ⟨t,?_,hb,((hz.pair hp').seq hc).weaken (by rw [zero_add]; exact le_rfl)
    (max_le (le_max_left ..) le_rfl)⟩
  intro j
  obtain ⟨l,rfl⟩ := (idx m).surjective j
  exact he l

end Rank2.Internal.Star.Radar
