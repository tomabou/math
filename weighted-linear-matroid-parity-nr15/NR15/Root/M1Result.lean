import NR15.Root.M1Label

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

open DNS DNS.Spine
variable {addr : Address} {h : Fin n → Fin n} {K : Matrix (Fin n) (Fin n) F}
  {f : Fin n → F} {s : Stars K h} {E' : (hubs s f).Resolution} {g' : Guide E'}
  {J : Hub h}

theorem remainder {S T X : Finset (Fin n)} {L : List (Section (Fin n) F)}
    (u : Reached K h X f T L S) (i : Fin n) :
    i ∈ S ↔ i ∈ T ∧ ∀ b ∈ L, i ∉ b.axes := by
  induction u with
  | stop => simp
  | head _ _ _ _ _ ih => rw [ih]; simp [and_assoc]

theorem rests {S : Finset (Fin n)} {L : List (Hub h)}
    (v : Path.Heads E' L.toFinset) (d : Path.covers E' L.toFinset)
    (u : Reached K h univ f univ (L.map (fun k => piece E' k (g'.pin k))) S)
    (i : Fin n) :
    i ∈ S ↔ E'.dark ((hubs s f).ofAxis i) := by
  rw [remainder u]
  simp only [mem_univ,true_and,List.forall_mem_map,piece_axes,Path.mem_scope]
  constructor
  · intro a
    by_contra b
    obtain ⟨l,m,t⟩ := d _ b
    exact a _ (List.mem_toFinset.mp m) t
  intro q k m y
  have e := E'.singleton (E'.eqv.symm y) (E'.inactive q)
  exact v.bright _ (List.mem_toFinset.mpr m) (e ▸ q)

theorem dark_list (w : Index addr n) (z : Shows (x,u) g')
    {S : Finset (Fin n)} (q : ∀ i, i ∈ S ↔ E'.dark ((hubs s f).ofAxis i)) :
    Stack.Lists (darks addr (x,u)) (S.image (place addr)) := by
  let b := fun j => decide (rateAt (x,u) (addr.2 j) = 0)
  have eq (i : Fin n) : b (place addr i) = true ↔ i ∈ S := by
    simp only [b,decide_eq_true_eq,w.2,z.speed,q]
    exact not_iff_not.mp Path.motion
  unfold darks
  convert Chain.take_lists w.1 b using 1
  ext j
  constructor
  · intro a
    obtain ⟨i,m,rfl⟩ := mem_image.mp a
    exact mem_filter.mpr ⟨named _ _,(eq i).mpr m⟩
  intro a
  obtain ⟨m,t⟩ := mem_filter.mp a
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ ((eq i).mp t)

abbrev Report (F : Type) := Inventory F × Stack
def Reports {I : Type} [DecidableEq I] [Fintype I] (K : Matrix I I F) (h : I → I)
    (e : I → ℕ) (f : I → F) (y : Report F) :=
  ∃ L T, Reached K h univ f univ L T ∧ Print e L y.1 ∧ Stack.Lists y.2 (T.image e)

theorem display_ok (w : Index addr n) (z : Shows (x,u) g') (p : InputOK (hubs s f) x) :
    Reports K h (place addr) f (display addr (x,u)) := by
  obtain ⟨L,a,b,d,c,v⟩ := ordered p z (s.neutral _) (s.noInside _)
  obtain ⟨T,q⟩ := run_m1 (p:=g'.pin) d b v c (fun _ => g'.atPin)
  exact ⟨_,_,q,printed w z p _ a,dark_list w z (rests d c q)⟩

theorem report (w : Index addr n) (p : InputOK (hubs s f) x) :
    Reports K h (place addr) f (display addr (steer x)) := by
  obtain ⟨E,g,z⟩ := NR53.Front.steered p
  exact display_ok w z p

end M1
end NR15.Root.Flag
