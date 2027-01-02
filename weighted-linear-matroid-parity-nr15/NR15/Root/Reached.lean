import NR15.Root.ResolveFlag

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS Hubs
variable {s₀ : Stars K h} {E : (hubs s₀ c).Resolution} {k l : Hub h}

inductive Reached (K : Matrix I I F) (h : I → I) (X : Finset I) (c : I → F) :
    Finset I → List (Section I F) → Finset I → Prop where
  | stop (S : Finset I) (zero : ∀ i ∈ S, c i = 0) : Reached K h X c S [] S
  | head {S T b L} (valid : Section.Cert K h b)
      (member : b.axes ⊆ S) (part : b.W ⊆ Space K h X c)
      (clear : Later K b.W (S \ b.axes)) (tail : Reached K h X c (S \ b.axes) L T) :
      Reached K h X c S (b::L) T

def Showing (E : (hubs s₀ c).Resolution) (S : Finset I) (L : List (Hub h)) :=
  (∀ k ∈ L, Path.scope E k ⊆ S) ∧
  ∀ i ∈ S, ¬ E.dark ((hubs s₀ c).ofAxis i) → ∃ k ∈ L, i ∈ Path.scope E k

theorem m1 {L : List (Hub h)} {p : Hub h → I}
    (b : Path.Heads E L.toFinset) (r : L.Nodup) (y : L.Pairwise (Path.ahead E))
    (v : Showing E S L) (w : ∀ k, E.full k → E.row k (p k) ≠ 0) :
    ∃ T, Reached K h univ c S (L.map (fun i => piece E i (p i))) T := by
  induction L generalizing S with
  | nil =>
    refine ⟨S,.stop _ fun i m => E.initial _ ?_⟩
    by_contra z
    obtain ⟨_,t,_⟩ := v.2 i m z
    exact List.not_mem_nil t
  | cons k L ih =>
    obtain ⟨q,a⟩ := List.nodup_cons.mp r
    obtain ⟨m,n⟩ := List.pairwise_cons.mp y
    have f : k ∈ (k::L).toFinset := by simp
    have ci : Path.Heads E L.toFinset :=
      b.sub (by rw [List.toFinset_cons]; exact subset_insert ..)
    have c' : Showing E (S \ Path.scope E k) L := by
      constructor
      · intro j x i u
        refine mem_sdiff.mpr ⟨v.1 _ (.tail _ x) u,fun z => q ?_⟩
        have e : k = j := b.apart _ f _ (List.mem_toFinset.mpr (.tail _ x))
          (E.eqv.trans (Path.mem_scope.mp z) (E.eqv.symm (Path.mem_scope.mp u)))
        rwa [e]
      intro i u e
      obtain ⟨j,y,m⟩ := v.2 _ (mem_sdiff.mp u).1 e
      exact ⟨j,(List.mem_cons.mp y).resolve_left
        (fun l => (mem_sdiff.mp u).2 (l ▸ m)),m⟩
    obtain ⟨T,t⟩ := ih ci a n c'
    refine ⟨T,.head (piece_cert (w k)) (by rw [piece_axes]; exact v.1 _ List.mem_cons_self)
      ?_ ?_ (by rwa [piece_axes])⟩
    · intro x u
      exact in_space s₀ (Path.whole (b.bright _ f) (piece_space (w _) u))
    rw [piece_axes]
    intro x u i z
    have d := piece_space (w _) u
    by_cases e : E.dark ((hubs s₀ c).ofAxis i)
    · exact Path.dark e (b.bright _ f) d
    obtain ⟨j,g,l⟩ := c'.2 i z e
    exact m _ g _ d i l

theorem run_m1 {L : List (Hub h)} {p : Hub h → I}
    (b : Path.Heads E L.toFinset) (r : L.Nodup) (y : L.Pairwise (Path.ahead E))
    (v : Path.covers E L.toFinset) (w : ∀ k, E.full k → E.row k (p k) ≠ 0) :
    ∃ T, Reached K h univ c univ (L.map (fun i => piece E i (p i))) T := by
  apply m1 b r y _ w
  refine ⟨fun _ _ => subset_univ _,?_⟩
  intro i _ t
  obtain ⟨k,m,z⟩ := v _ t
  exact ⟨k,List.mem_toFinset.mp m,Path.mem_scope.mpr z⟩

theorem available (s : Stars K h) (c : I → F) :
    ∃ L T, Reached K h univ c univ L T := by
  classical
  obtain ⟨E⟩ := (hubs s c).shared_pivot
  obtain ⟨G,b,v⟩ := Path.heads E
  obtain ⟨L,d,p₁,p⟩ := b.ordered (s.neutral c) (s.noInside c)
  have hL : L.toFinset = G := by
    ext k; rw [List.mem_toFinset,← p₁,@List.mem_toFinset _ (fun a b => Classical.propDecidable (a=b))]
  rw [← hL] at b v
  have w (k) : ∃ i, E.full k → E.row k i ≠ 0 := by
    by_cases e : E.full k
    · obtain ⟨i,m⟩ := Function.ne_iff.mp (E.nonzero e)
      exact ⟨i,fun _ => m⟩
    exact ⟨k.val,fun u => (e u).elim⟩
  choose r l using w
  exact ⟨_,run_m1 b d p v l⟩

end NR15.Root.Flag
