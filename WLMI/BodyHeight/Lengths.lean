import WLMI.BodyHeight.Prior

/-! # First-level arithmetic of the edge-length tables -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m : ℕ} {x y : V} {a b c : Twin.Tree}
  {L R : List Event}

def Additive (w : Fin n → ℚ) (u : ℕ) (L : List Event) (x : V) : Prop :=
  ∃ r : ℝ, x = .real r ∧ First w u L (.real r)

def Lengths (w : Fin n → ℚ) (u : ℕ) (L : List Event) (m : ℕ) (x : V) : Prop :=
  ∀ i : Fin m, Additive w u L (x.read i.val)

theorem Additive.extend (h : Additive w u L x) (R : List Event) : Additive w u (L++R) x := by
  obtain ⟨r,rfl,h⟩ := h
  exact ⟨_,rfl,h.ext R⟩

theorem Lengths.extend (h : Lengths w u L m x) (R : List Event) :
    Lengths w u (L++R) m x := fun i => (h i).extend _

theorem Additive.zero : Additive w u L (.real 0) := ⟨0,rfl,Level.seed .zero⟩
theorem Additive.one : Additive w u L (.real 1) := ⟨1,rfl,Level.seed .one⟩

theorem Additive.args (h : Additive w u L x) : Args (First w u L) x := by
  obtain ⟨r,rfl,h⟩ := h
  exact .real h

theorem Additive.add (h : Additive w u L (out a x)) (g : Additive w u L (out b x)) :
    Additive w u (L ++ ev (.seq (.pair a b) (.atom .add)) x)
      (out (.seq (.pair a b) (.atom .add)) x) := by
  rw [ev_seq,ev_atom,out_pair,out_seq,out_pair,out_atom,←List.append_assoc]
  obtain ⟨r,hr,ha⟩ := h
  obtain ⟨s,hs,hb⟩ := g
  rw [hr,hs]
  exact ⟨r+s,rfl,(ha.ext _).add (hb.ext _)⟩

theorem Additive.sub (h : Additive w u (L ++ ev a x) (out a x)) (g : Additive w u L (out b x)) :
    Additive w u (L ++ ev (.seq (.pair a b) (.atom .sub)) x)
      (out (.seq (.pair a b) (.atom .sub)) x) := by
  rw [ev_seq,ev_atom,out_pair,out_seq,out_pair,out_atom,←List.append_assoc,ev_pair,
    ←List.append_assoc]
  obtain ⟨r,hr,ha⟩ := h
  obtain ⟨s,hs,hb⟩ := g
  rw [hr,hs]
  refine ⟨r-s,rfl,?_⟩
  exact First.aggregate (o:=.sub) (.prod (.real (ha.ext _)) (.real ((hb.ext _).ext _)))
    (fun _ _ => trivial)

theorem ev_delay {X : Type} (k : ℕ) (f : Unit → Journal X) :
    (Journal.pay k f).events = (f ()).events := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem out_delay {X : Type} (k : ℕ) (f : Unit → Journal X) :
    (Journal.pay k f).erase.eval.1 = (f ()).erase.eval.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem fill_contains (f : Fin m → Journal V) (i : Fin m) :
    ∃ L R, (Journal.fill m f).events = L ++ (f i).events ++ R := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [Journal.fill,ev_delay,events_bind,events_bind,Journal.events,List.append_nil]
    cases i using Fin.cases with
    | zero => exact ⟨[],_,rfl⟩
    | succ i =>
      obtain ⟨l,r,h⟩ := ih (fun i => f i.succ) i
      exact ⟨(f 0).events ++ l,r,by rw [h]; simp only [List.append_assoc]⟩

theorem table_cell (i : Fin m) (c : Twin.Tree) (x : V) :
    (out (.table m c) x).read i.val = out c (.prod x (.nat i.val)) := by
  unfold out
  rw [observe,result_bind,Journal.erase_fill,Model.Log.eval_fill]
  simp only [Journal.erase,Model.Log.eval,Model.tableRun,Value.read,dite_eq_left i.isLt]

theorem Lengths.tabulate (c : Twin.Tree) (h : ∀ i : Fin m, ∀ a : List Event,
    Additive w u (L ++ a ++ ev c (.prod x (.nat i.val))) (out c (.prod x (.nat i.val)))) :
    Lengths w u (L ++ ev (.table m c) x) m (out (.table m c) x) := by
  intro i
  rw [table_cell]
  obtain ⟨a,b,hg⟩ := fill_contains (fun k : Fin m => observe c (.prod x (.nat k.val))) i
  unfold ev
  rw [observe,events_bind,Journal.events,List.append_nil,hg,←List.append_assoc,←List.append_assoc]
  exact (h i a).extend _

theorem Lengths.ones (m : ℕ) (x : V) :
    Lengths w u L m (out (.table m (.atom .one)) x) := by
  intro i
  rw [table_cell]
  exact Additive.one

theorem out_branch (a b c : Twin.Tree) (x : V) :
    out (.branch a b c) x = if (out a x).flag then out b x else out c x := by
  unfold out
  rw [observe,result_bind,out_delay]
  split <;> rfl

theorem length_update {K : Type} [Field K] [DecidableEq K]
    (h : Lengths w u L m x.fst) :
    let c := tree (Ball.weightCode (K:=K) (n:=m)).program
    Lengths w u (L ++ ev c x) m (out c x) := by
  apply Lengths.tabulate
  intro i a
  apply Additive.add
  · exact (h i).extend _
  · change Additive _ _ _ (out (.branch _ _ _) _)
    rw [out_branch]
    split
    · exact (h i).extend _
    · exact Additive.zero

end WLMI.BodyHeight
