import NR15.Root.ScanLeaf

/-! Opening and evaluating both children of an unconfirmed
interval. Before returning from the parent we have spent four
extra instructions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {D : Slices} {s u z : Work} {x : Job F}
  {i j k v B h : ℕ} {r q b : Index}

def memo (x : Job F) (s : Work) (r : Index) (v : ℕ) :=
  save s v (r v (src x)) (r v (dst x))

theorem toSibling (x : Job F) (s : Work) (v : ℕ) :
    leave x s (2*v) = start x s (2*v+1) := by
  have c : 2*v/2 = v := by omega
  simp [leave,c]

def returned (x : Job F) (s z : Work) (b : Index) (v : ℕ) :=
  if s.2.2.1 = z.2.2.1 then join z v (b v (src x)) (b v (dst x)) else z

theorem parent (v₀ : 0 < v) (w : Lower (2*v) (memo x s r v) r z b) :
    leave x z (2*v+1) = done x (returned x s z b v) v := by
  obtain ⟨_,e,q⟩ := w v (by omega)
  have c : (2*v+1)/2 = v := by omega
  simp only [leave,c,e,q,memo,save,store_same,show 2*v ≠ 2*v+1 by omega,
    ite_false,returned]
  split <;> rfl

theorem both_walk (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : s.2.2.1 < limit x)
    (p : replay x s r v ≠ true) (w : v < span x)
    (l : Answer x A U D (memo x s r v) r (2*v) h u q i)
    (t : Answer x A U D u q (2*v+1) h z b j) :
    Walk step (start x s v) (done x (returned x s z b v) v)
      (clock x (i+j+3)) (i+j+3) := by
  have v₀ := (mem_Ico.mp m).1
  obtain ⟨c,r⟩ := children m w
  have e := d.enter g m
  unfold replay at p
  rw [Request,RangeCheck.enter,ite_eq_right a.ne,ite_eq_right p,ite_eq_right (not_le.mpr w)] at e
  have a₀ := d.leave l.bank c (by omega)
  rw [toSibling] at a₀
  have b₀ := d.leave t.bank r (by omega)
  rw [parent v₀ (l.leaves.trans t.leaves (by omega))] at b₀
  have y := (((Walk.one e).trans l.walk).trans (Walk.one a₀)).trans
    (t.walk.trans (Walk.one b₀))
  rw [show i+j+3 = 1+i+1+(j+1) by omega,clock_add,clock_add,clock_add,clock_add]
  exact y

theorem both_emit (d : Ready x A U D)
    (m : v ∈ nodes (span x)) (w : v < span x)
    (l : Answer x A U D (memo x s r v) r (2*v) h u q i)
    (t : Answer x A U D u q (2*v+1) h z b j) :
    Emits (limit x) s.2.2 z.2.2 (score x A D v) := by
  rw [score,d.shape.split _ m w,delta_union]
  exact l.output.trans t.output (delta_disjoint (d.shape.apart _ m w))

theorem both_cost (l : Answer x A U D (memo x s r v) r (2*v) h u q i)
    (t : Answer x A U D u q (2*v+1) h z b j) :
    i+j+3 + 4*cells U (span x) b ≤ 5 + 4*cells U (span x) r +
      4*h*(z.2.2.1-s.2.2.1) := by
  have a := l.output.mono
  have p := t.output.mono
  have c := l.cost
  have j := t.cost
  simp only [memo,save] at a c
  rw [show z.2.2.1-s.2.2.1 = (u.2.2.1-s.2.2.1) + (z.2.2.1-u.2.2.1) by omega,Nat.mul_add]
  omega

end NR15.Root.DNS.RangeCheck
