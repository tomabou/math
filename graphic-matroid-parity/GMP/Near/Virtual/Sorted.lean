import GMP.Near.Virtual.Events

/-!
# Cost and order of the combined sweep
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Near.Sample

abbrev Schedule (s : Store) (a q : Tape) (R H : ℕ) (b : Array ℕ) :=
  Radix.Sorted (events a q) (stamp s a q R H) b

variable {s : Store} {a q : Tape} {R N K H u v i j e : ℕ}

theorem dimensions_eq (R K H : ℕ) (s : Store) (a q : Tape) :
    dimensions ((R,K,H),s,a,q) = ((events a q,radix R K H),14) := rfl

theorem boundary_spec (s : Store) (a : Tape) (R H e u : ℕ) :
    let z := boundary s R H e (item a u)
    z.1 = (if idAt a u = 0 then (R,0,0,0)
      else if e%2 = 0 then beginKey s a u else endKey s a H u) ∧ z.2 ≤ 14 := by
  have val : treeNode s (idAt a u) = (node s (idAt a u),1) := rfl
  have eq : (item a u).2 = idAt a u := rfl
  simp only [boundary,branch,Cost.bind,Cost.eq,Cost.mod,Cost.mul,Cost.sub,eq,val,ret,
    beginKey,endKey]
  by_cases zero : idAt a u = 0 <;> by_cases even : e%2 = 0 <;>
    simp [zero,even,owner]

theorem stamp_spec (R K H : ℕ) (s : Store) (a q : Tape) (e : ℕ) :
    let z := readStamp ((R,K,H),s,a,q) e
    z.1 = stamp s a q R H e ∧ z.2 ≤ 24 := by
  have val (a : Tape) (j : ℕ) : Cost.read a j (0,0) = (item a j,1) := rfl
  obtain ⟨spec,cost⟩ := boundary_spec s a R H e (e/2)
  simp only [readStamp,stamp,Cost.bind,size,Cost.mul,branch,Cost.lt,Cost.div,Cost.sub,val,ret,
    probeKey]
  by_cases lt : e < 2*a.size
  · simp [lt,spec]
    omega
  simp [lt]

theorem key_fits (h : Registry s R N K H a) (f : Sample.Fits R K q) (he : e < events a q) :
    Radix.Fits (radix R K H) (stamp s a q R H e) := by
  unfold stamp
  by_cases lt : e < 2*a.size
  · rw [ite_eq_left lt]
    dsimp only
    by_cases zero : idAt a (e/2) = 0
    · rw [ite_eq_left zero]
      simp only [Radix.Fits,radix]
      omega
    obtain ⟨r,valid⟩ := h.valid zero
    obtain ⟨_,l,u⟩ := h.tree.range _ valid
    have height := h.tree.height _ valid
    have count := h.tree.count
    rw [ite_eq_right zero]
    split <;> simp only [Radix.Fits,beginKey,endKey,radix] <;> omega
  rw [ite_eq_right lt]
  unfold events at he
  obtain ⟨r,v⟩ := f (e-2*a.size) (by omega)
  simp only [Radix.Fits,probeKey,radix]
  omega

private theorem chargeOrder {A : Type} {P : A → Prop} {x : Run Token} {m B : ℕ}
    {f : Token → Run A} (dim : x = ((m,B),14))
    (h : P (f (m,B)).1 ∧ (f (m,B)).2 ≤ 67+44*B+m*(8*24+119)) :
    P (Cost.bind x f).1 ∧ (Cost.bind x f).2 ≤ 82+44*B+311*m := by
  rw [dim]
  exact ⟨h.1,by simp only [Cost.bind]; omega⟩

theorem order_spec (h : Registry s R N K H a) (f : Sample.Fits R K q) :
    let z := order ((R,K,H),s,a,q)
    Schedule s a q R H z.1 ∧
      z.2 ≤ 82+44*radix R K H+311*events a q := by
  exact chargeOrder (P := Schedule s a q R H)
    (f := fun z => Radix.sort z.1 z.2 (readStamp ((R,K,H),s,a,q)))
    (dimensions_eq R K H s a q)
    (Radix.sort_spec (B := radix R K H) (c := 24) (key := stamp s a q R H)
      (f := readStamp ((R,K,H),s,a,q))
      (fun _ he => key_fits h f he) (fun e _ => stamp_spec R K H s a q e))

end GMP.Near.Virtual
