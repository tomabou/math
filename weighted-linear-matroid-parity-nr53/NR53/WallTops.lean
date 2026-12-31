import NR53.WallDepot

/-! Identify the last nonempty stage by a forward scalar maximum.
No reads above that stage can create records. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a

variable {bank : Bank F} {src : Source}
local notation "md₀" => WallOutput.lists o (readCutoff s Z t a)
local notation "q₀" => kit w bank a n src

variable {stock : Depot F} {i₀ j₀ : ℕ} {slot : ShellGroup s Z t a}
local notation "mdL" => ceiling (md₀)
local notation "mdS" => staged (md₀)
local notation "key₀" => handle s Z t a

structure Matches (o : WallOutput s Z t a) (w : Atlas F) (stock : Depot F) : Prop where
  list : ∀ (i : (Γ)) k, 0 < k → k ≤ stride w →
    OnList s Z t a (stock (handle s Z t a i) k)
      (staged (o.lists (readCutoff s Z t a)) i k) (safe o.vector i)
  domain : ∀ j < w.1.1.2, ∀ k, 0 < k → k ≤ stride w → 0 < (stock j k).1 →
    ∃ i, handle s Z t a i = j

omit [DecidableEq F] [Field F] in
theorem top_test (u : j₀ < w.1.1.2) :
    tops w stock j₀ ≤ stride w ∧ findTop stock j₀ (tops w stock j₀) = true ∧
    ∀ k ≤ stride w, findTop stock j₀ k = true → k ≤ tops w stock j₀ := by
  rw [tops,tab_in _ _ u]
  have e := largest_bound (findTop stock j₀) (fun k => (k:ℤ)) (stride w+1)
  have m := largest_spec (findTop stock j₀) (fun k => (k:ℤ)) (stride w+1)
  refine ⟨by omega,(m 0 (by omega) (by simp [findTop])).1,?_⟩
  intro k hk h
  exact_mod_cast (m k (by omega) h).2

omit [DecidableEq F] in
theorem Matches.found (v : Matches o w stock) (u : j₀ < w.1.1.2)
    (p : 0 < tops w stock j₀) : ∃ i, (key₀) i = j₀ := by
  obtain ⟨le,ok,_⟩ := top_test (stock := stock) u
  refine v.domain _ u _ p le ?_
  simpa [findTop,p.ne'] using ok

omit [DecidableEq F] in
theorem height_limit (o : WallOutput s Z t a) (i : (Γ)) :
    ceiling (o.lists (readCutoff s Z t a)) i ≤ 2*a+1 :=
  (ceiling_le _ i).trans ((min_le_right _ _).trans (Nat.sub_le _ _))

omit [DecidableEq F] in
theorem Matches.height (v : Matches o w stock) (eq : w.1.1.1 = a)
    (i : (Γ)) (u : (key₀) i < w.1.1.2) :
    tops w stock ((key₀) i) = (mdL) i := by
  obtain ⟨le,ok,best⟩ := top_test (stock := stock) u
  apply le_antisymm
  · by_cases q : tops w stock ((key₀) i) = 0
    · omega
    · have h := (v.list i _ (Nat.pos_of_ne_zero q) le).1
      simp [findTop,q,h] at ok
      exact (staged_bounds _ (List.getElem_mem ok)).2
  · by_cases q : (mdL) i = 0
    · omega
    · have h : (mdL) i ≤ stride w := by rw [stride,eq];exact height_limit o i
      obtain ⟨R,m⟩ := ceiling_last _ i (Nat.pos_of_ne_zero q)
      apply best _ h
      rw [findTop,(v.list _ _ (Nat.pos_of_ne_zero q) h).1]
      simp [List.length_pos_iff.mpr (List.ne_nil_of_mem m)]

end NR53.Ladder.Wall
