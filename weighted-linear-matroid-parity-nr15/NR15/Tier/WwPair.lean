import NR15.Tier.WwWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR15.Canopy
open scoped Classical
variable {n m s t k l i j a b c d r : ℕ} {e : Fin m ↪ Fin n}
  {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {R : ℕ → ℕ → Prop} {g h : Fin m}
set_option maxHeartbeats 900000

def Single (R : ℕ → ℕ → Prop) := ∀ ⦃a b c⦄, R a b → R a c → b = c

theorem Braid.pair {I : ℕ → ℕ → Prop}
    (v : Braid L J s t e R) (u : Single R) (g : R k l)
    (zero : I 0 0)
    (left : ∀ a < k, ∀ b ≤ l, (∀ i ∈ J l, e i ∉ L a) → I a b → I (a+1) b)
    (right : ∀ a ≤ k, ∀ b < l, (∀ i ∈ J l, i ∉ J b) → I a b → I a (b+1))
    (merge : ∀ a < k, ∀ b < l, R a b → J b ⊆ J l → I a b → I (a+1) (b+1)) :
    I k l := by
  let A := fun a => ∃ i ∈ J l, e i ∈ L a
  let B := fun b => ∃ i ∈ J l, i ∈ J b
  refine weave (A:=A) (B:=B) (R:=R) zero ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ x y _ _ => u x y)
  · exact fun a h b z w => left _ h _ z (fun i j y => w ⟨i,j,y⟩)
  · exact fun a h b z w => right _ h _ z (fun i j y => w ⟨i,j,y⟩)
  · rintro a h b z r _ ⟨i,y,j⟩
    exact merge _ h _ z r (v.fresh.nested (Nat.zero_le _) z.le (v.valid g).2 j y)
  · rintro a b c d x f p ⟨i,y,j⟩ ⟨t,u,s⟩
    exact v.sequence g f p x j s y u
  · rintro a h ⟨i,y,j⟩
    obtain ⟨b,d,q⟩ := v.lower g i y a h j
    exact ⟨b,d,q,_,y,(v.mem q).mp j⟩
  rintro b h ⟨i,y,j⟩
  obtain ⟨a,d,q⟩ := v.other g i y b h j
  exact ⟨a,d,q,_,y,(v.mem q).mpr j⟩

end NR15.Vote
