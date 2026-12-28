import GMP.Time.Search.DepotRefresh

/-!
# Epoch witnesses for every inserted arc and row
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def bornHere (a : Site) (p : Piece) (v : Pin) :=
  v = .pole p.src p.id ∨ Dawn a p.time v

def freshArcs (a : Site) (p : Piece) (A B : Relation) (x y : Batch) :=
  ∃ R, Added x y R ∧ (∀ u v, B u v ↔ A u v ∨ R u v) ∧
    ∀ u v, R u v → bornHere a p u ∨ bornHere a p v

theorem Admits.wired (e : Admits g p z x y₀ z' x' y₁)
    (a : Wired g z E) (h : Ready g z' v r) :
    ∃ F, Wired g z' F ∧ freshArcs z'.site p (direct z E) (direct z' F) y₀ y₁ := by
  cases e with
  | add rows Q cuts stamp link added =>
    obtain ⟨G,w,R,q,t,d⟩ := cuts.stage a
    refine ⟨_,w.register h stamp link,fun u v => R u v ∨ posting p Q u v,
      q.join added (fun _ _ => Iff.rfl),?_,?_⟩
    · intro u v
      rw [direct_install stamp,t,or_assoc]
    intro u v m
    rcases m with l|l
    · exact (d _ _ l).imp Or.inr Or.inr
    cases y : p.src with
    | true =>
      simp only [posting,y,ite_true,Print.source] at l
      exact .inl (.inl (by rw [y]; exact l.1))
    | false =>
      simp only [posting,y,Bool.false_eq_true,ite_false,Print.sink] at l
      exact .inr (.inl (by rw [y]; exact l.2))

theorem Frame.same (n : a.tree.Proper) : a.Prefix a :=
  ⟨rfl,rfl,rfl,le_rfl,n,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.join {d : Site} (p : a.Prefix b) (q : b.Prefix d) : a.Prefix d :=
  ⟨q.board.trans p.board,q.film.trans p.film,q.height.trans p.height,p.count.trans q.count,p.proper,
    fun i e => (q.shape i (e.trans_le p.count)).trans (p.shape i e),
    fun i e => (q.depth i (e.trans_le p.count)).trans (p.depth i e),
    fun i e => (q.parent i (e.trans_le p.count)).trans (p.parent i e),
    fun i e => (q.birth i (e.trans_le p.count)).trans (p.birth i e)⟩

theorem Cuts.prefix (h : Cuts g c z x y₀ z' x' y₁) (n : z.site.tree.Proper) :
    z.site.Prefix z'.site := by
  induction h with
  | nil => exact Frame.same n
  | step _ _ _ u _ _ ih => exact Frame.join ih u.adjust.toPrefix

theorem Cuts.timeline (h : Cuts g c z x y₀ z' x' y₁) :
    z'.history = z.history ∧ ∀ j, z.site.created z'.site j → z'.site.tree.birth j = c := by
  induction h with
  | nil => exact ⟨rfl,fun _ x => (x.2 x.1).elim⟩
  | @step a _ _ i w _ m idx _ q r _ ih =>
    refine ⟨ih.1,?_⟩
    intro j n
    by_cases b : a.site.tree.node j
    · exact (q.adjust.birth _ b.2).trans (ih.2 _ ⟨b,n.2⟩)
    exact (Site.created_birth (w:=w) q.leaf.1 ⟨n.1,b⟩).trans r

theorem Admits.timeline (h : Admits g p z x y₀ z' x' y₁) (n : z.site.tree.Proper) :
    z.site.Prefix z'.site ∧ z'.history = z.history ++ [p] ∧
      (∀ j, z.site.created z'.site j → z'.site.tree.birth j = p.time) ∧ z'.okay (p.time+1) := by
  cases h with
  | @add t _ _ _ rows _ e a _ _ =>
    obtain ⟨r,l⟩ := e.timeline
    refine ⟨e.prefix n,by simp [Rack.withPiece,r],l,
      fun j s => (a.1 j s).trans (Nat.le_succ _),?_⟩
    intro q h
    rcases List.mem_append.mp h with y|y
    · exact Nat.lt_succ_of_lt (a.2 q y)
    rw [List.mem_singleton.mp y]
    exact Nat.lt_succ_self _

end GMP.Search.Depot

