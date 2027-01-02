import NR53.SpliceDeskSuffix

/-! Each nontrivial direction uses one secondary number and one scalar. Zero records are valid for every unissued axis, without initializing its number. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}

def Slips (A : Posted F (Fin n)) (C : Mem (ℕ × F)) :=
  ∀ i : Fin n, (A.used i → ∃ j : Fin n, (C i.val).1 = j.val ∧
    A.v i = Skew.axis F i - (C i.val).2 • Skew.axis F j) ∧
    (¬A.used i → C i.val = (0,0))

theorem empty_slips (n : ℕ) (F : Type) [Field F] :
    Slips (Posted.nil : Posted F (Fin n)) (fun _ => (0,0)) :=
  fun _ => ⟨fun h => False.elim h,fun _ => rfl⟩

theorem slip_add {z : Fin n → F} (e : Slips A C)
    (a : m₀.1 = i₁.val) (l : Reserve.denotes m₀ z) (c : ¬A.used i₁) :
    Slips (A.add i₁ z) (store C i₁.val m₀.2) := by
  obtain ⟨j,k,h,g,rfl⟩ := l
  have q := Fin.ext (h.symm.trans a)
  subst j
  intro i
  by_cases p : i = i₁
  · subst i
    rw [store_same]
    refine ⟨fun _ => ⟨k,g,?_⟩,fun u => (u (.inl rfl)).elim⟩
    simp [Posted.add]
  rw [store_other _ _ (Fin.val_ne_of_ne p)]
  constructor
  · intro y
    have r := Or.resolve_left (show i = i₁ ∨ A.used i from y) p
    rw [A.same c r]
    exact (e i).1 r
  intro q
  exact (e i).2 (fun t => q (.inr t))

theorem slip_cross (f : Function.Injective ρ)
    (d : Log.Mixed J S G w.dye (writtenSet u.L) u.order u.next (w.unpassed ρ N) ρ)
    (r : w.Passed ρ old pins N u names B v₀ p₀) (c : Slips u.L C) :
    Slips v₀.L C := by
  intro i
  obtain ⟨p,y,_⟩ := w.span_values f r i
  constructor
  · intro h
    by_cases b : i ∈ w.Stretch ρ N B
    · obtain ⟨_,a,l,_⟩ := mem_filter.mp b
      have z : ¬u.L.used i := fun t => disjoint_left.mp d.separate
        (mem_filter.mpr ⟨mem_univ _,t⟩) (w.unpassed_iff.mpr ⟨a,l⟩)
      refine ⟨⟨0,Nat.zero_lt_of_lt i.isLt⟩,?_,?_⟩
      · rw [(c i).2 z]
      rw [(c i).2 z,y,ite_eq_left b]
      simp
    rw [y,ite_eq_right b]
    exact (c i).1 ((p.mp h).resolve_left b)
  exact fun z => (c i).2 (fun t => z (p.mpr (.inr t)))

/-! Specify the chronological log as scalar views of the mixed file and the sparse direction records. No table is materialized at a skip. -/
def spliceBook (J : ℕ) (G : Log.Book) (p : ℕ) (C : Mem (ℕ × F)) : Front.Book F :=
  fun i => (decide (0 < Log.whenAt J G p i),C i)

def spliceLog (a : Front.Data F) (J : ℕ) (G : Log.Book) (p : ℕ) (C : Mem (ℕ × F)) :
    Reserve.Log F :=
  ((a,spliceBook J G p C,Log.whenAt J G p),Log.reverseAt J G p,p)

theorem splice_stamp (h : w.Spliced J S G ρ N u) (i : Fin n) :
    Log.whenAt J G u.next i.val = if u.L.used i then u.order i else 0 := by
  rw [Log.Mixed.stamp h]
  simp only [writtenSet,mem_filter,mem_univ,true_and]

theorem splice_order (h : w.Spliced J S G ρ N u) (i : Fin n) (l : u.L.used i) :
    1 < u.order i := by
  have g := (Log.Mixed.stream h).atTime i (mem_filter.mpr ⟨mem_univ _,l⟩)
  omega

theorem splice_data (h : w.Spliced J S G ρ N u) (c : Slips u.L C) :
    Front.Stored (spliceBook J G u.next C) u.L := by
  refine ⟨fun i => ?_,fun i l => (c i).1 l⟩
  simp only [spliceBook,decide_eq_true_eq,w.splice_stamp h]
  exact ⟨fun p => by_contra (fun v => by rw [ite_eq_right v] at p;omega),
    fun p => by rw [ite_eq_left p];exact Nat.zero_lt_of_lt (w.splice_order h i p)⟩

theorem splice_written (h : w.Spliced J S G ρ N u) (c : Slips u.L C)
    (m : InputOK w.afterHubs a₀) :
    Reserve.Written w.afterHubs (spliceLog a₀ J G u.next C) u.L u.order u.next := by
  refine ⟨⟨m,w.splice_data h c,?_,w.splice_order h⟩,?_,?_,rfl⟩
  · intro i l
    exact (w.splice_stamp h i).trans (ite_eq_left l)
  · intro i l
    exact Log.Mixed.back h (mem_filter.mpr ⟨mem_univ _,l⟩)
  simp [spliceLog,Log.reverseAt]

end NR53.Front.Look
