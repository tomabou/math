import NR15.Root.WhitePass

/-! Peeling all isolated hubs and all proportional white stars at once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def Free (K : Matrix I I F) (χ : I → Bool) (h : I → I) (i : I) :=
  Off K (h i) ∨ ∀ j, h j = h i → Related K χ (h i) j

def loose (x : Surface F) (o : Mem ℕ) (m : Mask) (i : ℕ) :=
  decide ((heap x (o i)).1 = 0) || !(m (o i))
def free (x : Surface F) (o : Mem ℕ) (m : Mask) :=
  Stack.spread (listAll x) (fun _ => false) (loose x o m)
def eligible (x : Surface F) (o : Mem ℕ) (m : Mask) :=
  Stack.takeIf (free x o m) (listAll x) (listAll x).1

theorem detected (p : Prepared K L e χ U k x δ) (h₁ : ∀ i, o (e i) = e (h i))
    {m : Mask} (g : GoodThrough K χ h e (listAll x) (listAll x).1 m) (i : I) :
    free x o m (e i) = true ↔ Free K χ h i := by
  have d : support ((listAll x).front (listAll x).1) = names e := p.all.1
  rw [free,Stack.spread_on (p.present _),loose,h₁]
  simp [zero_iff p,g (h i),d,named,Free]

theorem inspect_all (p : Prepared K L e χ U k x δ)
    (h₁ : ∀ i, o (e i) = e (h i)) (g : banks x U d r) :
    ∃ y : Output, ∃ f b, CheckAll ((x,o),d) y (Engine.time (Chain.cap x) b)
      ∧ banks x U y.1 f ∧ (∀ i, free x o y.2 (e i) = true ↔ Free K χ h i) ∧
      (listAll x).1+1 ≤ b ∧
      b+funds U k f ≤ (listAll x).1*(each (Chain.cap x)+1)+1+funds U k r := by
  obtain ⟨y,f,t,a,c,q,u⟩ := inspect p h₁ g le_rfl
  refine ⟨y,f,t+((listAll x).1+1),?_,c,detected p h₁ q,by omega,?_⟩
  · exact Sequence.pass (m:=fun z : Plan F => (listAll z.1.1).1) a (Engine.time_pos _ (by omega))
      (Engine.time_mono _ (by omega))
  rw [Nat.mul_add,Nat.mul_one]; omega

theorem white_free (p : ∀ j, h (h j) = h j)
    (d : ∀ i j, χ i = χ j → K i j = 0)
    (u : Proper h K S) (m : i ∈ S) (y : ∀ j ∈ S, χ j = false) :
    Free K χ h i := by
  by_cases v : Off K (h i)
  · exact .inl v
  have q : h i ∈ S := u.2.2.1 _ m _ (p i)
  obtain ⟨l,b⟩ := not_forall.mp v
  have f : l ∉ S := fun r => b (d _ _ ((y l r).trans (y _ q).symm))
  right
  intro j t
  have z := u.2.2.1 _ m _ t
  obtain ⟨c,_,w⟩ := factor u.2.2.2 q z ⟨l,f,b⟩
  refine ⟨y _ q,y _ z,c,fun k => ?_⟩
  by_cases g : k ∈ S
  · rw [d _ _ ((y _ g).trans (y _ z).symm),d _ _ ((y _ g).trans (y _ q).symm),mul_zero]
  exact w _ g

theorem lower (p : ∀ j, h (h j) = h j)
    (d : ∀ i j, χ i = χ j → K i j = 0) (n : ∀ i, ¬Free K χ h i)
    (x : Surface F) (u : Proper h K S) : base x ≤ mass (weight x χ) S := by
  by_contra t
  have y (i) (g : i ∈ S) : χ i = false := by
    cases q : χ i
    · rfl
    have a := mono (w:=weight x χ) (singleton_subset_iff.mpr g)
    rw [mass,sum_singleton,weight,q] at a
    exact (t a).elim
  obtain ⟨i,m⟩ := u.1
  exact n i (white_free p d u m y)

end NR15.Root.DNS.Spine
