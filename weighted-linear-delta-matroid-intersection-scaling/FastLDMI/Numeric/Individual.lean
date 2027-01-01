import FastLDMI.Numeric.Width
import FastLDMI.Numeric.Drop

/-!
# Events at the end of numerical movement

A clean vertex forms a union of zero-distance classes. Local maximality
therefore clears both terminals at every clean selected vertex of rule 3.
Together with the zero-edge count this gives a geometric decrease. For
the other rules the next zero edge or tight pair is certified unless the
common ceiling was attained.
-/

namespace FastLDMI.Numeric.Tree

open Finset LDMI

variable {T V I K : Type} [DecidableEq V] {B C : Tree T V} {v : V}
    {d : V → ℕ} {P : Finset V} {order : List V}

theorem Clean.zero (h : B.Clean v) (sh : B.Shape)
    {i j : T} (hi : B.pos i = v) (z : B.distance i j = 0) : B.pos j = v := by
  by_contra ne
  have hv := sh.placed i
  rw [hi] at hv
  obtain ⟨e,⟨he,t,c⟩,_⟩ := sh.route _ hv _ (sh.placed j) (Ne.symm ne)
  have p := h e ((B.mem_incident _ _).mpr ⟨he,t⟩)
  have pos : 0 < B.distance i j := by
    rw [distance,hi]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,he,by rw [if_pos c]; exact p⟩
  omega

omit [DecidableEq V] in
theorem distance_comm (B : Tree T V) (i j : T) : B.distance i j = B.distance j i := by
  apply sum_congr rfl
  intro e _
  simp only [split,ne_comm (a:=B.side e (B.pos i))]

variable [Fintype T] [DecidableEq T]

theorem Clean.locality (h : B.Clean v) (sh : B.Shape) (i j : T) (_ : i ≠ j)
    (z : CutList.dist B.cuts i j = 0) :
    (i ∈ B.here univ v ↔ j ∈ B.here univ v) := by
  rw [cuts_distance,Int.natCast_eq_zero] at z
  simp only [mem_here,mem_univ,true_and]
  exact ⟨fun a => h.zero sh a z, fun b => h.zero sh b (by rw [distance_comm,z])⟩

theorem group_inter (B : Tree T V) (U : Finset T) (v : V) :
    U ∩ B.here univ v = B.here U v := by
  ext
  simp

variable [Fintype I] [DecidableEq I] [Field K] {S : Chart T I K}
    {M : Mat (Axes T I) K} {t : Finset T} {f : Finset I}

theorem Clean.cleared (h : B.Clean v) (sh : B.Shape)
    (lo : S.lower B.cuts) (step : S.Step t f M) (mx : S.maximum t f)
    (few : B.degree v ≤ 2) (eq : B.number S.live v = B.degree v)
    {i j : T} {g : Finset I} (ne : i ≠ j) (a : B.pos i = v) (b : B.pos j = v)
    (tight : S.tight {i,j} g) :
    B.Vacant (S.live \ t) v := by
  have le := step.local_max lo (step.stopped_of_max mx) (B.here univ v)
    (h.locality sh) tight
  have sub : ({i,j} : Finset T) ⊆ B.here univ v := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp_all only [mem_here,mem_univ,and_self]
  rw [inter_eq_left.mpr sub,card_pair ne,group_inter] at le
  have included : B.here t v ⊆ B.here S.live v := filter_subset_filter _ step.chosen.1.1
  have bound := card_le_card included
  have rest : B.here (S.live \ t) v = B.here S.live v \ B.here t v := by
    ext
    simp only [mem_here,mem_sdiff]
    tauto
  unfold number at eq
  rw [Vacant,number,rest,card_sdiff_of_subset included]
  omega

variable {h : ℕ} {size : V → ℕ}

theorem Selection.clear (sel : B.Selection S.live h size .individual P)
    (sh : B.Shape) (width : B.Width S P true (B.limit none order) d)
    (lo : (S.priceUp (B.prices d)).lower (B.shorten d).cuts)
    (step : (S.priceUp (B.prices d)).Step t f M)
    (mx : (S.priceUp (B.prices d)).maximum t f)
    (hv : v ∈ P) (clean : (B.shorten d).Clean v) :
    (B.shorten d).Vacant (S.live \ t) v := by
  obtain ⟨few,eq,_⟩ := (sel.individual rfl).2 v hv
  rcases width.localEvent rfl v hv with bound|gap
  · rcases Width.hit bound with e|⟨e,he,z⟩
    · cases e
    · have := clean _ he
      omega
  · obtain ⟨i,j,g,ne,a,b,tight⟩ := gap.tight
    exact clean.cleared (S:=S.priceUp (B.prices d)) (sh.shorten d) lo step mx few eq ne a b tight

theorem Selection.contract (sel : B.Selection S.live h size .individual P)
    (sh : B.Shape) (width : B.Width S P true (B.limit none order) d)
    (lo : (S.priceUp (B.prices d)).lower (B.shorten d).cuts)
    (step : (S.priceUp (B.prices d)).Step t f M)
    (mx : (S.priceUp (B.prices d)).maximum t f)
    (norm : (B.shorten d).Normalized C (S.live \ t) order) :
    16*C.verts.card ≤ 15*B.verts.card := by
  have lower := (sel.individual rfl).1
  have count := norm.individual sel.subset sel.independent
    (fun _ hv => sel.clear sh width lo step mx hv)
  change C.verts.card + P.card ≤ B.verts.card at count
  omega

omit [DecidableEq I] in
theorem Width.advance {c : Option ℕ}
    (width : B.Width S P false (B.limit c order) d) (hv : v ∈ P) :
    c = some (d v) ∨ (B.shorten d).zeroEdges.Nonempty ∨
      ¬ (S.priceUp (B.prices d)).stopped := by
  obtain ⟨w,hw,ob⟩ := width.event rfl
  rcases ob with bound|gap
  · rcases Width.hit bound with e|⟨e,he,z⟩
    · rw [width.shared rfl _ hv _ hw]
      exact Or.inl e
    · exact Or.inr (Or.inl ⟨e,mem_filter.mpr ⟨(mem_incident .. |>.mp he).1,z⟩⟩)
  · obtain ⟨i,j,g,ne,_,_,tight⟩ := gap.tight
    exact Or.inr (Or.inr (fun stop => stop _ _ tight (card_pair ne)))

end FastLDMI.Numeric.Tree
