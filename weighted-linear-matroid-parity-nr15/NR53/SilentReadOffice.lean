import NR53.SilentReadView

/-! Even a dormant part or a part merged into another group gives the same header as in the explicit representation. -/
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
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}

theorem file_title {old : MemoRef} (fr : Delayed.Frame V u.M u.L u.order)
    (d : w.Spliced J S G ρ B u) (h : w.HeadsAt ρ tips)
    (t : w.Labeled ρ N u names extras)
    (r : w.Filed ρ N (oldRead old) pins names tips u.L u.M d₀ k)
    (C : Mem (ℕ × F)) (g : w.peel.Tops) :
    Reserve.atKey (exposed ((J,G),u.next,C) ((old,pins),tips,extras) d₀)
      (Reserve.addr w.afterHubs (w.afterHubs.leader u.M g)) = Reserve.title (u.M g) := by
  let a := w.afterHubs.leader u.M g
  let j := Reserve.addr w.afterHubs a
  let z : Strip F := ((J,G),u.next,C)
  let v : Keys := ((old,pins),tips,extras)
  let b := exposed z v d₀
  have q := r.cells g
  change (if (d₀.2 j).2.1 = 0 then w.DefaultTitle ρ N (oldRead old) pins names tips u.L a
    (Reserve.title (u.M g)) else d₀.2 j = Reserve.title (u.M g)) at q
  change Reserve.atKey b j = Reserve.title (u.M g)
  have m : isBegun z tips j = true ↔ w.Begun tips u.L a := w.begun_test d h C a
  by_cases l : (d₀.2 j).2.1 = 0
  · rw [ite_eq_left l] at q
    rcases q with q|⟨y,p,r⟩
    · have e : ¬w.Begun tips u.L a := by
        intro p
        have u₀ := w.begun_live h fr p
        rw [show u.M a = u.M g from fr.anchor g] at u₀
        have z₀ : (u.M g).time = 0 := congrArg (fun x : Reserve.Header => x.2.1) q
        exact u₀.ne' z₀
      have x : b.2 j = (j,0,false) := by
        change presentTitle z v d₀ j = _
        rw [presentTitle,ite_eq_left l,ite_eq_right (mt m.mp e)]
      rw [Reserve.atKey,x,q]
      exact ite_eq_left rfl
    have x : b.2 j = Reserve.title (u.M g) := by
      change presentTitle z v d₀ j = _
      rw [presentTitle,ite_eq_left l,ite_eq_left (m.mpr y)]
      exact (w.hidden_exact (tips:=tips) t d p C).trans r.symm
    have u₀ := w.begun_live h fr y
    rw [show u.M a = u.M g from fr.anchor g] at u₀
    rw [Reserve.atKey,x]
    exact ite_eq_right (show (Reserve.title (u.M g)).2.1 ≠ 0 from Nat.ne_of_gt u₀)
  have x : b.2 j = d₀.2 j := by change presentTitle z v d₀ j = _;rw [presentTitle,ite_eq_right l]
  rw [ite_eq_right l] at q
  rw [Reserve.atKey,x,ite_eq_right l,q]

/-! One compact state yields the required mathematical office before, during and after an explicit rank. -/
abbrev Tablet (F : Type) := Strip F × Keys × Reserve.Dir × Ids

def asOffice (a : Front.Data F) (p : Tablet F) : Reserve.Office F :=
  (history a p.1,exposed p.1 p.2.1 p.2.2.1)

structure Houses (ρ : Fin n → ℕ) (N B : ℕ) (names : Mem ℕ)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (S : Finset ℕ) (k : ℕ) (p : Tablet F) : Prop where
  frontier : p.1.2.1 = u.next
  mixed : w.Spliced p.1.1.1 S p.1.1.2 ρ B u
  slips : Slips u.L p.1.2.2
  heads : w.HeadsAt ρ p.2.1.2.1
  labels : w.Labeled ρ N u names p.2.1.2.2
  directory : w.Filed ρ N (oldRead p.2.1.1.1) p.2.1.1.2 names p.2.1.2.1 u.L u.M p.2.2.1 k

theorem as_office {p : Tablet F} (fr : Delayed.Frame V u.M u.L u.order)
    (d : w.Houses ρ N B names u S k p) (a : InputOK w.afterHubs a₀) :
    Reserve.Implements w.afterHubs (asOffice a₀ p) k u := by
  rcases p with ⟨⟨⟨J,G⟩,r,C⟩,⟨⟨old,pins⟩,tips,extras⟩,t⟩
  obtain ⟨rfl,g,l,q,y,f⟩ := d
  exact ⟨w.splice_written g l a,⟨f.height,f.tree,w.file_title fr g q y f C⟩⟩

/-! Initialize a new stop by retaining the order file, old names and old heads, and allocating only constant defaults. -/
section
variable {p : Tablet F}

def tabletStart (J : ℕ) (G : Log.Book) (old : MemoRef) (pins tips : Mem ℕ) : Tablet F :=
  (((J,G),2,fun _ => (0,0)),((old,pins),tips,fun _ => 0),Reserve.clear,Reserve.nil)

def advanceTo (p : Tablet F) (t : ℕ) : Tablet F :=
  ((p.1.1,t,p.1.2.2),p.2)

theorem house_start (d : Log.Shows J S G w.dye w.ranksIn ρ)
    (q : w.HeadsAt ρ tips) (old : MemoRef) (pins : Mem ℕ)
    (h : logFactor (Fintype.card w.peel.Tops) ≤ k) :
    w.Houses ρ 0 0 emptyNames (Delayed.Desk.init w.afterHubs) S k
      (tabletStart J G old pins tips) := by
  exact ⟨rfl,w.splice_begin d,empty_slips n F,q,
    w.label_start (w.names_empty ρ _),w.file_blank ρ (oldRead old) pins emptyNames tips h⟩

end

end NR53.Front.Look
