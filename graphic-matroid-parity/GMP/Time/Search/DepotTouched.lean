import GMP.Time.Search.DepotFan

/-!
# Every physical split arc has a relay born at the current insertion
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

def Dawn (a : Site) (c : ℕ) (u : Pin) := a.live u ∧ a.born u = c

theorem Frame.dawn (h : a.Prefix b) (m : Dawn a c u₀) : Dawn b c u₀ :=
  ⟨h.live m.1,(h.born m.1).trans m.2⟩

theorem edge_dawn (q : a.Valid N K H) (n : a.tree.node i)
    (e : a.Static i u₀ u₁) (r : a.tree.birth i = c) :
    Dawn a c u₀ ∨ Dawn a c u₁ := by
  obtain ⟨l,m⟩ := q.active n e
  cases e with
  | link | rise | select => exact .inl ⟨l,r⟩
  | one | low | high => exact .inr ⟨m,r⟩

theorem transfer_dawn (n : a.tree.node i) (e : transfer a i p u₀ u₁) (r : a.tree.birth i = c) :
    Dawn a c u₀ ∨ Dawn a c u₁ := by
  cases j : p.src with
  | true =>
    simp only [transfer,j,ite_true,Print.source] at e
    rw [e.2.2]
    exact .inr ⟨⟨rfl,n⟩,r⟩
  | false =>
    simp only [transfer,j,Bool.false_eq_true,ite_false,Print.sink] at e
    obtain ⟨⟨t,_,rfl⟩,_⟩ := e
    exact .inl ⟨⟨rfl,n⟩,r⟩

theorem Cut.dawn (q : Cut g z i w) (h : Wired g z E) (s : extra z i w u₀ u₁) :
    Dawn (z.site.expand i w) w.2.1 u₀ ∨ Dawn (z.site.expand i w) w.2.1 u₁ := by
  rcases s with ⟨_,v,e⟩|⟨_,l,_,_,e⟩
  · exact edge_dawn (h.good.expand (w:=w) q.leaf q.balance q.now.1) v.1 e
      (Site.created_birth q.leaf.1 v)
  exact transfer_dawn (q.child l).1 e (Site.created_birth q.leaf.1 (q.child l))

def Staged (c : ℕ) (z z' : Rack) (E F : Posts) (x y : Batch) :=
  ∃ R, Added x y R ∧ (∀ u v, direct z' F u v ↔ direct z E u v ∨ R u v) ∧
    ∀ u v, R u v → Dawn z'.site c u ∨ Dawn z'.site c v

theorem Cuts.stage (q : Cuts g c z x y₀ z' x' y₁) (h : Wired g z E) :
    ∃ F, Wired g z' F ∧ Staged c z z' E F y₀ y₁ := by
  induction q with
  | nil =>
    refine ⟨E,h,mute,same _,by simp [mute],?_⟩
    exact fun _ _ e => e.elim
  | step m idx _ cut r added ih =>
    obtain ⟨G,y,R,w,t,d⟩ := ih
    refine ⟨_,cut.wired y m idx,fun u v => R u v ∨ _,w.join added (fun _ _ => Iff.rfl),?_,?_⟩
    · intro u v
      rw [cut.extra_iff,t,or_assoc]
    intro u v e
    rcases e with b|a
    · exact (d _ _ b).imp (Frame.dawn cut.adjust.toPrefix) (Frame.dawn cut.adjust.toPrefix)
    rw [← r]
    exact cut.dawn y a

end GMP.Search.Depot

