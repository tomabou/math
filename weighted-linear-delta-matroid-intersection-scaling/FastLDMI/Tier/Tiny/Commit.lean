import FastLDMI.Tier.Tiny.Copy

/-! # Combining a completed local solve with all earlier ones -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}


open Pulse Trial

structure Applied (g : V → V) (h : V) (w : Work V K) (y : Store V K)
    (R : Matrix V V K) (w' : Work V K) : Prop where
  here : Twin (partOf g h) y w'.output
  away : ∀ i, i ≠ h → Twin (partOf g i) w.output w'.output
  internal : Aligned g w'.output.B
  links : w'.links = Table.inBasis R w.links
  extra : w'.extra = w.extra * R⁻¹

theorem Running.commit (s : Running m δ Q Y x L J X B S w M A)
    (p : h ∉ S) (k : Slice m δ Q Y (partOf x.m h) x y L N R)
    (f : Confined (partOf x.m h) R) (u : IsUnit R.det)
    (t : Applied x.m h w y R w') :
    Running m δ Q Y x L J X B (insert h S) w' (replace (partOf x.m h) M N) (R*A) := by
  refine ⟨?_,?_,?_,replace_grouped s.coordinates _ _,t.internal,?_,?_,?_⟩
  · rw [Matrix.det_mul]
    exact u.mul s.unit
  · exact (Aligned.confined f (fun i j a b => (belongs.mp a).trans (belongs.mp b).symm)).mul s.basis
  · exact confined_mul (f.widen (fun i b => mem_insert.mpr (.inl (belongs.mp b))))
      (s.rest.widen (fun i a => mem_insert_of_mem a))
  · rw [t.links,s.links,inBasis_mul]
  · rw [t.extra,s.extra,Matrix.mul_inv_rev,Matrix.mul_assoc]
  intro i e
  by_cases d : i = h
  · subst i
    obtain ⟨a,b⟩ := s.on_new p R
    exact k.copy t.here (replace_here _ M N) a b
  have z := apart (g:=x.m) d
  obtain ⟨a,b⟩ := on_old f u z A
  have old := s.current i (e.imp_left fun m => (mem_insert.mp m).resolve_left d)
  exact old.copy (t.away i d) (replace_away z M N) a b

def applyTo (r : Axis V) (l : List V) (w : Work V K) (y : Store V K)
    (E : Matrix (V ⊕ V) V K) : Pulse (Work V K) := do
  let p ← ref w.output
  let o ← copy l p y
  let v ← ref w.links
  let u ← bothWrite r l v E
  let b ← ref w.extra
  let a ← overwrite r l b fun i j => Pulse.cell E (inr i) j
  ref (Work.mk o u a)

theorem applyTo_ok (r : Axis V) (d : l.Nodup) (v : ∀ i, i ∈ l ↔ partOf g h i)
    (t : Aligned g w.output.B) (a : Alt w.links) (b : Between g w.links)
    (k : Columns (partOf g h) (inputs w.links w.extra) E R)
    (f : Confined (partOf g h) R) (u : IsUnit R.det) (y : Store V K) :
    Applied g h w y R (applyTo r l w y E).val := by
  simp only [applyTo,bind_val,ref_val]
  exact ⟨copy_here d v w.output y,fun i e => copy_away d v (apart e) w.output y,copy_internal d v t y,
    bothWrite_ok r d v f u k a (fun _ _ i j => b _ _ ((belongs.mp i).trans (belongs.mp j).symm)),
    overwrite_ok r d v f u k⟩

end
end FastLDMI.Tier.Tiny
