import NR15.Root.HiGraph

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
variable {X : Type} {G : Graph X} {x : X} {u i j k : ℕ} {s t : State}

structure Update (G : Graph X) (x : X) (u k : ℕ) (s t : State) : Prop where
  legal : Legal G x t
  mono : ∀ i, (s.1 i).1 ≤ (t.1 i).1
  stable : ∀ i, done s i → (t.1 i).1 = (s.1 i).1
  settled : ∀ i, done t i ↔ done s i
  closed : (s.1 u).1 ≤ (t.1 (G.dst x u k)).1 + G.fee x u k

theorem Legal.relax (r : Legal G x s) (ok : G.OK x) (hu : u < G.n x)
    (p : done s u) (last : ∀ i < G.n x, done s i → (s.1 u).1 ≤ (s.1 i).1) (hk : k < G.deg x u) :
    Update G x u k s (relax G x u k s) := by
  let i := G.dst x u k
  let m := (s.1 u).1 - G.fee x u k
  have hi : i < G.n x := ok _ hu k hk
  unfold Search.relax
  dsimp only
  split
  case isFalse h =>
    exact ⟨r,fun _ => le_rfl,fun _ _ => rfl,fun _ => Iff.rfl,by omega⟩
  rename_i inc
  change (s.1 i).1 < m at inc
  have mp : 0 < m := Nat.zero_lt_of_lt inc
  have off : ¬done s i := fun h => inc.not_ge ((Nat.sub_le _ _).trans (last i hi h))
  let v : State := (store s.1 i (m,(s.1 u).2),store s.2 i m)
  have mono : ∀ j, (s.1 j).1 ≤ (v.1 j).1 := by
    intro j
    by_cases e : j = i
    · subst j;simpa [v] using inc.le
    simp [v,store_other _ _ e]
  have stable : ∀ j, done s j → (v.1 j).1 = (s.1 j).1 := by
    intro j h
    have e : j ≠ i := by rintro rfl; exact off h
    simp [v,store_other _ _ e]
  have settled : ∀ j, done v j ↔ done s j := by
    intro j
    by_cases e : j = i
    · subst j;rw [iff_false_intro off];simp [v,done,mp.ne']
    simp [done,v,store_other _ _ e]
  refine ⟨?_,mono,stable,settled,?_⟩
  · change Legal G x v
    constructor
    · refine ⟨fun j h => (r.lower _ h).trans (mono _),?_⟩
      intro j h a
      by_cases e : j = i
      · subst j
        simpa only [v,i,m,store_same] using (r.path u hu p.2).step hu hk
      simp only [v,store_other _ _ e] at a ⊢
      exact r.path _ h a
    · intro j h
      by_cases e : j = i
      · subst j; simp [v]
      simpa only [v,store_other _ _ e] using r.live j h
    intro j h a l d
    have t := (settled j).mp a
    rw [stable j t]
    by_cases e : l = i
    · subst l;simpa only [v,store_same] using
        (show m ≤ (s.1 j).1 from (Nat.sub_le ..).trans (last j h t))
    simpa only [v,store_other _ _ e] using r.past j h t l d
  simp only [store_same]
  omega

end Search
end NR15.Root.High
