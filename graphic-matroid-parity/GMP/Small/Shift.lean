import GMP.Small.Climb

/-! # Offsets under a successful union -/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy Finset

variable {n e : ℕ} {g : Graph n e} {d : Cells} {c : Color n}
  {S : Finset (Fin e)} {p : Fin n → Bit} {z : Fin e → Bit}
  {a b : Fin n} {i : Fin e}

def delta (p : Fin n → Bit) (z : Bit) (uv : Endpoints n) :=
  z + p uv.1 + p uv.2

def shifted (c : Color n) (a : Fin n) (k : Bit) (p : Fin n → Bit) :=
  fun v => p v + if c v = a then k else 0

def Correct (g : Graph n e) (S : Finset (Fin e)) (z : Fin e → Bit) (p : Fin n → Bit) :=
  ∀ i ∈ S, p (g i).1 + p (g i).2 = z i

theorem Pinned.shifted_eq (h : Pinned c p) (d : Valid c d) (hb : c b = b)
    (ne : a ≠ b) (k : Bit) :
    Pinned (merge c a b) (shifted c a k p) := by
  intro v
  have zero : p b = 0 := hb ▸ h b
  by_cases eq : c v = a
  · simp [shifted,merge,redirect,eq,zero,hb,ne.symm]
  simp [shifted,merge,redirect,eq,h v,d.fixed]

theorem Correct.shifted_eq (h : Correct g S z p) (const : ∀ j ∈ S, c (g j).1 = c (g j).2)
    (ne : a ≠ b) (dir : Direction a b (c (g i).1) (c (g i).2)) :
    Correct g (insert i S) z (shifted c a (delta p (z i) (g i)) p) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|old
  · obtain ⟨x,y⟩|⟨x,y⟩ := dir <;>
      simp only [shifted,delta,x,y,ne.symm,ite_true,ite_false,add_zero]
    · rw [add_comm (z j),add_comm _ (p (g j).2),add_assoc,add_comm _ (p (g j).2)]
      abel_nf
      simp [two_smul,CharTwo.add_self_eq_zero]
    · rw [add_comm _ (p (g j).2),←add_assoc,←add_assoc,←add_assoc]
      abel_nf
      simp [two_smul,CharTwo.add_self_eq_zero]
  unfold shifted
  rw [const _ old,add_add_add_comm,h _ old,CharTwo.add_self_eq_zero,add_zero]

theorem Connects.merge (h : Connects g S c)
    (dir : Direction a b (c (g i).1) (c (g i).2)) :
    Connects g (insert i S) (Greedy.merge c a b) := by
  intro t ok v
  have prev := h t (fun j hj => ok j (mem_insert_of_mem hj))
  have eq := ok i (mem_insert_self i S)
  rw [prev,prev (g i).2] at eq
  have ab : t a = t b := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq
    exact eq.symm
  rw [prev v]
  by_cases e : c v = a <;> simp [Greedy.merge,redirect,e,ab]

theorem Links.attach {x y : Values} (h : Links d e p x)
    (v : Valid c d) (z : Pinned c p) (ha : c a = a) (hb : c b = b)
    (ne : a ≠ b) (k : Bit) (eq : ∀ j : Fin n,
      y (e+j.val) = x (e+j.val) + if j = a then k else 0) :
    Links (Greedy.attach d a.val b.val).1 e (shifted c a k p) y := by
  intro i j par
  rw [v.parent_update] at par
  rw [eq]
  by_cases ia : i = a
  · subst i
    rw [ite_eq_left rfl] at par
    have bj : b = j := Fin.ext par
    subst j
    have za : p a = 0 := ha ▸ z a
    have zb : p b = 0 := hb ▸ z b
    simp [shifted,h a a (v.root _ ha).1,ha,hb,ne.symm,za,zb]
  rw [ite_eq_right ia] at par
  have same : c i = c j := by
    by_cases ci : c i = i
    · have ij : i = j := Fin.ext (((v.root _ ci).1).symm.trans par)
      exact congrArg c ij
    obtain ⟨u,pu,r,_⟩ := v.link i ci
    have uj : u = j := Fin.ext (pu.symm.trans par)
    exact uj ▸ r.symm
  unfold shifted
  rw [ite_eq_right ia,h _ _ par,same,add_add_add_comm (p i) _ (p j),
    CharTwo.add_self_eq_zero]

end GMP.Small
