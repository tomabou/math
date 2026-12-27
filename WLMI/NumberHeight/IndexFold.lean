import WLMI.NumberHeight.IndexAtom

/-! # The height charged for a loop on shape data -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

def Works (C : Machine K) (i : ℕ) (p : Twin.Tree) :=
  ∀ {b : ℕ}, 1 ≤ b → i ≤ b → ∀ {x : V}, Clean b x →
    C.safe (rise (depth p) b) p x ∧ Clean (rise (depth p) b) (C.out p x)

theorem Works.fold (D : Numbers C) (en : n ≤ 2^i)
    (hp : Works C i p) (hq : Works C i q) : Works C i (.fold n p q) := by
  intro b he hb x hx
  rw [depth]
  let cost := fun t => rise (depth p + (n-t) * depth q) b
  let I := fun t v => Clean (cost t) v
  have first := hp he hb hx
  have init : I n (C.out p x) := by
    simpa only [I,cost,Nat.sub_self,Nat.zero_mul,add_zero] using first.2
  have step (t : ℕ) (ht : t < n) (y : V) (hy : I (t+1) y) :
      C.safe (rise (depth p + n*depth q) b) q (.prod x (.prod (.nat t) y)) ∧
        I t (C.out q (.prod x (.prod (.nat t) y))) := by
    have hu : b ≤ cost (t+1) := rise_in ..
    have hn : t ≤ 2^i := ht.le.trans en
    have hg := hq (he.trans hu) (hb.trans hu)
      ((hx.mono hu).prod (((Clean.nat hn).mono (hb.trans hu)).prod hy))
    have eq : rise (depth q) (cost (t+1)) = cost t := by
      unfold cost
      rw [←rise_add,Nat.add_assoc,←Nat.succ_mul,show (n-(t+1)).succ=n-t by omega]
    rw [eq] at hg
    exact ⟨C.mono hg.1 (rise_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _) _),hg.2⟩
  exact ⟨D.laws.fold I (C.mono first.1 (rise_le (Nat.le_add_right ..) _)) init step,
    D.fold I init (fun t ht y hy => (step t ht y hy).2)⟩

end WLMI.ThreadBits.Indexing
