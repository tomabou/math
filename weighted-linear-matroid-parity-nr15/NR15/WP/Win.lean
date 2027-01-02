import NR15.WP.Script

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

/-- Every later coarsening of the certified classes decodes this same
script to the optimal witness. No path is materialized during comparison. -/
def Win (p : Atlas R V A) (a b : Col F) (l : List (Action F)) (S : Finset ℕ) :=
  ∀ q, p.Next q → ∃ P, Best R (Pair V A a b) P ∧ q.Describes l S P

variable {L : List (Action F)} {f : Ref F}
theorem win0 (p : Atlas R V A) (h : Best R (Pair V A a b) S) (v : Disjoint S V) :
    p.Win a b [] S := fun _ _ => ⟨S,h,nil _ v⟩

theorem Win.later (h : p.Win a b L S) (k : p.Next q) : q.Win a b L S :=
  fun _ e => h _ (k.trans e)

theorem Win.exists (w : p.Win a b L S) : ∃ P, Best R (Pair V A a b) P :=
  let ⟨_,x,_⟩ := w p (.refl _)
  ⟨_,x⟩

theorem Win.distinct (w : p.Win a b L S) : ¬Miss R V A a b := by
  obtain ⟨P,e⟩ := w.exists
  exact fun h => h.fail e.sub e.ok

theorem Win.swap (h : p.Win a b L S) : p.Win b a L S := by
  intro q e; obtain ⟨P,k,v⟩ := h _ e; exact ⟨P,k.swap,v⟩

theorem Win.back (h : p.Win a (b - t • a) L S) : p.Win a b L S := by
  intro q e; obtain ⟨P,k,v⟩ := h _ e; exact ⟨P,k.unsub,v⟩

theorem Win.pivot (h : p.Win (A i) b L S) (u : Fork R V a b i) (g : DP.Open R V A) :
    p.Win a b (take F i :: L) S := by
  intro q e
  obtain ⟨P,k,v⟩ := h _ e
  exact ⟨_,u.ends.best g.dag u.transit u.row u.left u.right k,v.pick u.transit⟩

theorem same_chain (v : Chain D A c Q) (h : ∀ i ∈ D, a i = c i) :
    Chain D A a Q := by
  cases v with
  | done z => exact .done fun i hi => (h i hi).trans (z i hi)
  | step u e l w => exact .step u (by rwa [h _ u]) (fun j hj k => (h j hj).trans (l _ hj k)) w

theorem Win.restore (h : p.Win a b L S) (g : DP.Open R V A) (u : p.Agrees i a)
    (v : p.Agrees i c) (w : Present R c)
    (r : ∀ j ∈ R, readAt A f j = c j) :
    p.Win c b (hold i f :: L) S := by
  intro q e
  obtain ⟨P,k,m⟩ := h _ e
  obtain ⟨D,t⟩ := chain_ex g.dag (q.group i).rows (q.group i).sub c
  exact ⟨_,Cut.Tag.mend (u.later e) g.dag g.live k (v.later e) w (fun _ _ _ => rfl) t,
    m.reset (same_chain t (fun j hj => r j ((q.group i).rows hj)))⟩

theorem Win.alter (h : p.Win a b L S) (g : DP.Open R V A) (u : p.Agrees i a)
    (r : ∀ j ∈ R, j ∉ (p.group i).part → d j = b j) :
    p.Win a d L S := by
  intro q e
  obtain ⟨P,k,m⟩ := h _ e
  obtain ⟨D,t⟩ := chain_ex g.dag (p.group i).rows (p.group i).sub a
  have w := Cut.Tag.mend u g.dag g.live k u k.live (d:=b) (fun _ _ _ => rfl) t
  exact ⟨_,Cut.Tag.mend u g.dag g.live k u k.live r t,by rwa [w.unique k]⟩

end Atlas
end NR15.WP
