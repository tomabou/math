import NR15.Root.HighSignal
import NR15.Root.HiSupply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Lines
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Cabinet F} {s : Search.Labels} {a : Mem ℕ}

def raw (z : Cabinet F) (a : Mem ℕ) : Core F := (z.1.1.1.1,z.1.1.1.2,a)
def score {n : ℕ} (s : Search.Labels) (i : Fin n) := (s i.val).1

section
variable (v : InputOK R z.1.1.1.1)
include v

theorem proper (a : Mem ℕ) : Proper (raw z a) := by
  rw [Proper,raw];dsimp only
  rw [v.length]
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  rw [v.hub j,v.hub,R.own]
  exact ⟨Fin.isLt _,rfl⟩

theorem via (l : Respects d z) (i : Fin n) (k : ℕ)
    (e : k < (graph F).deg (prepare (raw z a)) i.val) :
    ∃ j : Fin n, (graph F).dst (prepare (raw z a)) i.val k = j.val ∧
      d.val i j ≤ (graph F).fee (prepare (raw z a)) i.val k := by
  have b : i.val < (raw z a).1.1.1 := i.isLt.trans_eq v.length.symm
  let m := target (prepare (raw z a)) i.val k
  let j : Fin n := ⟨m,(ok (proper v a) _ b k e).trans_eq v.length⟩
  refine ⟨j,rfl,?_⟩
  by_cases g : k < 3
  · have h : currentPin n z i = currentPin n z j := by
      have t : z.1.1.1.1.2.1 j.val = z.1.1.1.1.2.1 i.val := by
        change (raw z a).1.2.1 (target (prepare (raw z a)) i.val k) = _
        rw [small g]
        exact (Chain.same b (proper v a) k).2
      rw [(printed v).1]
      apply Fin.ext
      exact ((v.hub _).symm.trans (t.symm.trans (v.hub _)))
    rw [l.same _ _ h]
    exact Nat.cast_nonneg _
  by_cases f : Front.edge z.1.1.1.1 i.val (k-3) = 0
  · have h : j = i := Fin.ext (by change m = _;simp [m,target,g,prepare,raw,f])
    rw [h,d.self];exact Nat.cast_nonneg _
  have eq : j.val = k-3 := by change m = _;simp [m,target,g,prepare,raw,f]
  have y := l.edge i j (by change Front.edge _ _ _ ≠ 0;rw [eq];exact f)
  simp only [evalAt,eq] at y
  simp only [graph,fee,prepare,raw,ite_eq_right g]
  omega

theorem route (l : Respects d z) {i j m : ℕ}
    (p : Search.Path (graph F) (prepare (raw z a)) j i m) (e : 0 < m) :
    ∃ b : Fin n, j = b.val ∧ ∀ t : Fin n, i = t.val → d.val b t + m ≤ a j := by
  induction p with
  | root h =>
    let b : Fin n := ⟨j,h.trans_eq v.length⟩
    refine ⟨b,rfl,?_⟩
    intro t q
    rw [show t = b from Fin.ext q.symm,d.self,zero_add];exact le_rfl
  | @step i m k p t f ih =>
    let u : Fin n := ⟨i,t.trans_eq v.length⟩
    obtain ⟨b,rfl,h⟩ := ih (by omega)
    obtain ⟨c,hc,lt⟩ := via v l u k f
    refine ⟨b,rfl,?_⟩
    intro y hy
    have : c = y := Fin.ext (hc.symm.trans hy)
    subst y
    have := h u rfl
    have := d.tri b u c
    change _ < m - (graph F).fee (prepare (raw z a)) u.val k at e
    change _ + ((m - (graph F).fee (prepare (raw z a)) u.val k:ℕ) : ℤ) ≤ _
    omega

end
end Lines
end NR15.Root.High
