import NR53.RapidNormalize

/-! A separate trace per axis of every occurrence before merging adjacent directives. Popping the coefficient of the pivot removes its identity contribution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

def delta (x : Slip F (Fin n)) (i : Fin n) : F :=
  x.values i - (if i = x.center then 1 else 0)

inductive Traced (i : Fin n) : Pile F → List (Slip F (Fin n)) → Prop
  | nil {h : Pile F} (b : h.2.1 = 0) : Traced i h []
  | out {h : Pile F} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∉ x.domain) (a : Traced i h xs) : Traced i h (x::xs)
  | hit {h : Pile F} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∈ x.domain) (b : 0 < h.2.1) (p : 0 < h.1)
      (w : x.width = (h.1:ℤ)) (v : delta x i = (Pile.top h).2.2.1)
      (a : Traced i (Pile.pop h) xs) : Traced i h (x::xs)

theorem avoids (a : Traced i h xs) (b : h.2.1 = 0) : ∀ x ∈ xs, i ∉ x.domain := by
  induction a with
  | nil => simp
  | out r a ih => simpa using And.intro r (ih b)
  | hit _ y => omega

theorem append_left (a : ∀ x ∈ xs, i ∉ x.domain) (c : Traced i h ys) :
    Traced i h (xs++ys) := by
  induction xs with
  | nil => exact c
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at a
    exact .out a.1 (ih a.2)

theorem append_right (c : Traced i h xs) (a : ∀ x ∈ ys, i ∉ x.domain) :
    Traced i h (xs++ys) := by
  induction c with
  | nil b => simpa only [List.nil_append,List.append_nil] using append_left (ys:=[]) a (Traced.nil (i:=i) b)
  | out r _ ih => exact .out r ih
  | hit r b p w v _ ih => exact .hit r b p w v ih

theorem live (g : Rapid.Good n z) (b : 0 < (z.2.2 i.val).2.1) : 0 < (z.2.2 i.val).1 := by
  obtain ⟨a,p,h,S,T,s,π,c,_,r⟩ := g.shelves
  have v : a i ∈ S := by
    by_contra d
    exact b.ne' (c.off i d)
  rw [(c.old i v).height] at b
  rw [(c.old i v).len]
  exact Nat.pos_of_ne_zero (mt ((r _ v i rfl).1.head.mp) b.ne')

end NR53.Phys.Reader.Collect.Balance
