import NR15.Root.ScanInvariant

/-! Directly answered interval queries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {D : Slices} {s u z : Work} {x : Job F}
  {i j k v B h : ℕ} {r q b : Index}

def united (s : Work) (r : Index) (v i j : ℕ) :=
  store r v (after (s.1 v) (r v) i j)

theorem Lower.join (s : Work) (r : Index) (v i j : ℕ) :
    Lower v s r (RangeCheck.join s v i j) (united s r v i j) :=
  fun _ a => ⟨store_other _ _ a.ne,store_other _ _ a.ne,rfl⟩

theorem Lower.save (s : Work) (r : Index) (v i j : ℕ) :
    Lower v s r (RangeCheck.save s v i j) r :=
  fun _ a => ⟨rfl,rfl,store_other _ _ a.ne⟩

def replay (x : Job F) (_s : Work) (r : Index) (v : ℕ) :=
  decide (r v (src x) = r v (dst x)) && agree x v

theorem Ready.close (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (p : replay x s r v ≠ true)
    (z : score x A D v = ∅) :
    let i := r v (src x)
    let j := r v (dst x)
    Certified A U D (span x) (join s v i j).1 (united s r v i j) ∧
      cells U (span x) (united s r v i j) + 1 = cells U (span x) r := by
  have q := delta_empty.mp z
  have a : r v (src x) ≠ r v (dst x) := by
    intro u
    exact p (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true u,(d.check g m u).mp q⟩)
  exact ⟨g.combine m d.left d.right ⟨_,d.nz,q⟩,g.saves m d.left d.right a⟩

theorem Ready.cheap (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : s.2.2.1 ≤ limit x)
    (p : s.2.2.1 = limit x ∨ replay x s r v = true) (h : ℕ) :
    Answer x A U D s r v h s r 1 := by
  have e : Request x s r v = done x s v := by
    unfold Request RangeCheck.enter
    unfold replay at p
    rcases p with y|y <;> simp [y]
  have u : s.2.2.1 = limit x ∨ score x A D v = ∅ := by
    refine p.imp_right ?_
    intro k
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp k
    exact delta_empty.mpr ((d.check g m (of_decide_eq_true p)).mpr q)
  exact ⟨g,Lower.same _ _ _,silent a u,.one (e ▸ d.enter g m),by omega⟩

theorem Ready.bottom (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : s.2.2.1 < limit x)
    (p : replay x s r v ≠ true) (w : span x ≤ v) (h : ℕ) :
    ∃ z b k, Answer x A U D s r v h z b k := by
  have l := d.enter g m
  have e := d.atLeaf m w
  by_cases c : agree x v = true
  · have z : score x A D v = ∅ := delta_empty.mpr (e.mpr c)
    obtain ⟨b,t⟩ := d.close g m p z
    unfold replay at p
    rw [Request,RangeCheck.enter,ite_eq_right a.ne,ite_eq_right p,ite_eq_left w,ite_eq_left c] at l
    refine ⟨_,_,1,b,Lower.join _ _ _ _ _,silent a.le (Or.inr z),.one l,?_⟩
    omega
  have r₀ : score x A D v = {pos x v-1} :=
    delta_leaf (d.shape.last _ m w) (mt e.mp c)
  unfold replay at p
  rw [Request,RangeCheck.enter,ite_eq_right a.ne,ite_eq_right p,ite_eq_left w,ite_eq_right c] at l
  refine ⟨emit s (pos x v-1),r,1,g,fun _ _ => ⟨rfl,rfl,rfl⟩,?_,.one l,by omega⟩
  rw [r₀]
  exact found a _

end NR15.Root.DNS.RangeCheck
