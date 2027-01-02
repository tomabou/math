import NR53.TieLabNear

/-! For an arbitrary tight rival, use the actual owner pointer of its first physical leg. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Wedge.Recover Ordinary
variable {Q : H → Tagged F (Fin n) (Fin p)}
  {y : Recovery.Labels.Return F}
open Packing
open Recovery.Extract
open Recovery (Region)
variable {d₀ : IndexStack F} {l : Answer} {opt : ℕ × ℕ × Bool}

def label (z : Depot F) (v : Addr) (j : ℕ) := z.1.1.1.2.1 (v.1 j)

local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))
local notation "rc" => (Sum.inl : Fin p → Name p S)

theorem label_eq (c : Chart A w J S L z R P f m g)
    {v : Addr} (e : Names (layout τ) v) (j : Fin p) :
    label z v j.val = (R.hub (R.ofAxis (τ.fst (rc j)))).val := by
  unfold label
  rw [e.tip]
  exact c.stack.root.data.hub _

theorem rivals {v : Addr} (q : Source A w J S τ C s z)
    (c : Chart A w J S L z R P f m g)
    (b : Feasible A w L J S) (e : Masks l J S) (a : Branched.Light S z)
    (labelled : Names (layout τ) v) (h : Tight A w L J S K T) :
    (compact (litData (start z 0).1.1)).Nearby T.card
      (4*((J ∆ K).image (fun j : Fin p => label z v j.val)).card) := by
  classical
  obtain ⟨e₁,e₂⟩ := e.sel
  subst J S
  let G := (Substitute.Pool.chosen p l.1 ∆ K).image
    (fun j : Fin p => R.ofAxis (τ.fst (.inl j)))
  have i : Function.Injective (fun x => (R.hub x).val) :=
    Fin.val_injective.comp (Function.LeftInverse.injective R.own)
  have t : (fun j : Fin p => label z v j.val) =
      (fun x => (R.hub x).val) ∘ (fun j : Fin p => R.ofAxis (τ.fst (.inl j))) :=
    funext (label_eq c labelled)
  rw [t,← image_image,card_image_of_injective _ i]
  have sl : Front.sparse R₀ (solver z) :=
    ((neat c.stack.root.data).mp (a.at_start c.length)).slim
  have row (i : ↥(Substitute.Pool.chosen r l.2)) :
      (m (g i)).val < (solver z).1.2 := by rw [← c.pins.slot]; exact a.2 i
  obtain ⟨E,inj,_⟩ := c.posted b
  have d₁ := c.stack.saved.shape paint_odd
  have d₂ : Skew.Hubs.Shape R₀ (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1) P :=
    ⟨d₁.real,d₁.place⟩
  refine terminal_near (Y:=(start z 0).1.1) (s:=l) (G:=G) E sl inj c.pins.inject
    (Source.singles c) row c.pins.slot h.sub ?_
  exact (zero_grade (S:=others R₀ f ∩ ↑G) d₂ c.stack.root.priced).mp
    (q.real_minor c h (fun _ u => mem_image_of_mem _ u))

end

/-! Two scalar lookups give an owner for every input pair in the reader's current state. -/
section
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}

section
open scoped symmDiff

def owner (s : State F) (j : ℕ) := label s.2.1.1 s.2.1.2.2 j
def names (a : Settings) (s : State F) (j : Fin a.1.2) := owner s j.val

theorem located (q : Open a A w L s) :
    ∀ K T, Tight A w L (selected a s) (live a s) K T →
      (call a s).1.Nearby T.card (4*(((selected a s) ∆ K).image (names a s)).card) := by
  intro K T t
  obtain ⟨n,τ,C,σ,g,e,_,_⟩ := q.full.shared
  obtain ⟨M,_,_,_,_,_,_,_,_,_,_,b⟩ := q.full.ready
  have h : M = n := b.length.symm.trans g.filed.length
  subst M
  exact rivals g b q.valid e.mask q.full.sparse e.names t

end

/-! The comparison charge counts hidden physical owners, independently of the number of coordinates in each. -/
def hidden (a : Settings) (s : State F) (V : Selection a.1.2) :=
  (univ \ (visible a ∪ V)).image (names a s)

def affordable (a : Settings) (s : State F) (A : Mat F a.1.1 a.1.2) :=
  ∃ V, Controlled A V ∧ (hidden a s V).card ≤ 4*radius a

theorem affordable.see (g : affordable a s A) (q : Open a A w L s) :
    Radius A w L (selected a s) (live a s) (call a s).1 (visible a) (radius a) := by
  obtain ⟨V,t,b⟩ := g
  apply radius_of_owners (V:=V) (G:=hidden a s V) (located q)
  · intro j i h
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,fun u => (mem_union.mp u).elim i h⟩)
  · exact b
  · exact fun _ _ e => t _ _ _ _ q.valid.basis e.basis e.sub

def follows (a : Settings) (s y : State F) :=
  ∀ i j, names a s i = names a s j → names a y i = names a y j

theorem follows.smaller (e : follows a s y) (V : Selection a.1.2) :
    (hidden a y V).card ≤ (hidden a s V).card := by
  classical
  let key (k : ℕ) := if h : ∃ i, names a s i = k then names a y h.choose else 0
  have t : names a y = key ∘ names a s := by
    funext i
    have u : ∃ j, names a s j = names a s i := ⟨i,rfl⟩
    exact (e u.choose i u.choose_spec).symm.trans (by simp only [Function.comp_apply,key,dite_eq_left u])
  unfold hidden
  rw [t,← image_image]
  exact card_image_le

theorem affordable.keep (g : affordable a s A) (e : follows a s y) :
    affordable a y A := by
  obtain ⟨V,t,b⟩ := g
  exact ⟨V,t,(e.smaller V).trans b⟩

end

end NR53.Branched.Rescan.Renew
