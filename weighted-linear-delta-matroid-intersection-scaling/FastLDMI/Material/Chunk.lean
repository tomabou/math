import FastLDMI.Material.Base

/-!
# A single chunk of the sparse materialization

A simultaneous update is never split across chunks. Inside a
chunk its serialized groups can be split at arbitrary recursion cuts.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}
variable {G : Sq K m}

def chunk (d : Bank) (H : ℕ) (h : m ≤ n) (G : Sq K m) (xs : Program K m) :
    Result (Sq K m) :=
  let x := allocate h G
  let t := encode h m xs
  let y := evaluate d H x.value t.value
  let z := readCore h y.value
  ⟨z.value,1+x.cost+1+t.cost+1+y.cost+1+z.cost⟩

def chunkCost (C ε : ℝ) (n u M : ℕ) (xs : Program K m) :=
  (charge C ε n+2048)*n*(n*u+2*M*breadth xs)+512*xs.length

private theorem account {r c l x y w b : ℕ} (a : 0 < n) (z : 0 < u) (h : m ≤ n)
    (e : 2*w ≤ n) (t : l ≤ x+2*w) (p : y ≤ 2+264*x+256*(n+1)*w)
    (q : b ≤ (c+400)*n*(n*u+M*(2*r))+42*l) :
    1+rowCost n n 12+1+y+1+b+1+rowCost m m 7 ≤
      (c+2048)*n*(n*u+2*M*r)+512*x := by
  have d : 1+rowCost n n 12+1+y+1+42*l+1+rowCost m m 7 ≤
      1648*n*n+512*x := by
    unfold rowCost loopCost
    nlinarith
  have v := Nat.mul_le_mul_left (1648*n) ((Nat.le_mul_of_pos_right n z).trans
    (Nat.le_add_right _ (2*M*r)))
  rw [show M*(2*r) = 2*M*r by ring] at q
  rw [show c+2048=c+400+1648 by omega,Nat.add_mul,Nat.add_mul]
  omega

theorem chunk_spec (z : Regime d ε C H n u M) (h : m ≤ n) (a : Alt G) (g : Legal xs H)
    (e : m+width xs ≤ n) (f : 2*width xs ≤ n) :
    (chunk d H h G xs).value = applyList G xs ∧
    (chunk d H h G xs).cost ≤ chunkCost C ε n u M xs := by
  obtain ⟨v,t⟩ := encode_spec h e
  have s := compile_shape h g e
  obtain ⟨x,y⟩ := evaluate_spec z (base_alt h a) (s.bounded g) (s.reads.trans f)
  simp only [chunk,allocate_eq,v,x,readCore_eq,compile_spec h le_rfl (base_free h G) e,base_core]
  refine ⟨trivial,?_⟩
  unfold bill at y
  rw [s.extra] at y
  exact account z.positive z.up h f s.length t y

end
end FastLDMI.Material
