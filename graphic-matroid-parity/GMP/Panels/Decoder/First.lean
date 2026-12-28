import GMP.Panels.Decoder.Parity

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


namespace Odd

def update (q : ℕ × ℕ × ℕ) :=
  branch (Cost.eq q.2.2 0) (fun _ => ret q.2.1)
    (fun _ => branch (Cost.eq q.2.2 q.1) (fun _ => ret q.2.1)
      (fun _ => branch (Cost.eq q.2.1 0) (fun _ => ret q.2.2)
        (fun _ => branch (Cost.eq q.2.1 q.2.2) (fun _ => ret 0) (fun _ => ret q.2.1))))

theorem update_expr : Expr Bit update := by certify_cost

theorem update_spec (s a b : ℕ) :
    (update (s,a,b)).1 = step s a b ∧ (update (s,a,b)).2 ≤ 8 := by
  simp only [update,branch,Cost.eq,ret,step,decide_eq_true_eq]
  by_cases h : b=0
  · simp [h]
  by_cases g : b=s
  · subst s
    simp [h]
  simp only [h,g,ite_false,or_self]
  split
  · simp
  split <;> simp

abbrev Scan := (ℕ × ℕ) × Array ℕ × Array ℕ

def scanAt (i : ℕ) (q : Scan × ℕ) :=
  Cost.bind (Cost.read q.1.2.1 i 0) fun j =>
  Cost.bind (Cost.read q.1.2.2 j 0) fun x =>
  Cost.bind (update (q.1.1.2,q.2,x)) fun a => ret (q.1,a)

def scan (q : Scan) := loop q.1.1 scanAt (q,0)

theorem scan_checked : Checked Bit scan := by
  have mv : Move Bit (fun q : Scan => (q,0)) := by certify_cost
  have body : Checked Bit (fun q : Scan × ℕ => loop q.1.1.1 scanAt q) := by
    certify_cost [update_expr]
  have ok := Checked.input mv body
  exact ok

variable {idx arr : Array ℕ} {key : Fin p → ℕ} {π : Equiv.Perm (Fin p)}

theorem scan_spec (ord : Encodes idx (Fin.val ∘ π)) (data : Encodes arr key)
    (sorted : Monotone (key ∘ π)) (s : ℕ) :
    let z := scan ((p,s),idx,arr)
    z.1.1 = ((p,s),idx,arr) ∧ Ready (parity key) s z.1.2 ∧ z.2 ≤ 1+p*15 := by
  let I := fun i (q : Scan × ℕ) =>
    q.1 = ((p,s),idx,arr) ∧ Ready (counted (key ∘ π) i) s q.2
  have init : I 0 (((p,s),idx,arr),0) := ⟨rfl,seed _ _⟩
  have body (i) (h : i < p) (u : Scan × ℕ) (old : I i u) :
      I (i+1) (scanAt i u).1 ∧ (scanAt i u).2 ≤ 13 := by
    rcases u with ⟨u,a⟩
    obtain ⟨rfl,ok⟩ := old
    let j : Fin p := ⟨i,h⟩
    have read : idx[i]? = some (π j).val := ord.2 j
    obtain ⟨eq,c⟩ := update_spec s a (key (π j))
    simp only [scanAt,Cost.bind,Cost.read,ret,read,data.2 (π j),Option.getD_some,eq]
    exact ⟨⟨rfl,count_step sorted j ok⟩,by omega⟩
  obtain ⟨ok,tm⟩ := loop_bound I init body
  simp only [I,count_last,parity_perm] at ok
  exact ⟨ok.1,ok.2,tm⟩

end Odd

end GMP.Panels.Decoder
