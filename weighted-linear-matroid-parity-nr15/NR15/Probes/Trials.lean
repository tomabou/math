import NR15.Init.Assemble

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ


abbrev Test := ℕ × ℕ × ℕ
abbrev Schedule := List Test
variable {t : Test} {xs : Schedule}

def entry (D : Level M) (vecs : Mem (Vector F)) (i : ℕ) := D.token i (vecs i)
def tests (D : Level M) (vecs : Mem (Vector F)) : Schedule → List (Msg F)
  | [] => [quit F]
  | (t::xs) => beginRoot F (t.1+1) :: probe (entry D vecs t.2.1,entry D vecs t.2.2) :: tests D vecs xs

theorem len (D : Level M) (vecs : Mem (Vector F)) (xs : Schedule) :
    (tests D vecs xs).length = 2*xs.length+1 := by
  induction xs <;> simp only [tests,List.length_cons,List.length_nil] <;> omega

theorem tests_real : ∀ m ∈ tests D vecs xs, real m = true := by
  induction xs with
  | nil => simp only [tests,List.mem_singleton];rintro _ rfl;rfl
  | cons t xs ih =>
    intro m h
    simp only [tests,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · rfl
    · rfl
    exact ih m h

structure Table (D : Level M) (G : Finset ℕ) (C : Columns F) (vecs : Mem (Vector F)) : Prop where
  low : ∀ i ∈ G, D.cut ≤ i
  small : ∀ i ∈ G, i < M.tickets
  shown : ∀ i ∈ G, Back.Shown (vecs i) D.cut (C i)
  pure : ∀ i ∈ G, Only R M.hue (C i) (M.ink i)
  short : ∀ i ∈ G, Short R (C i) D.cut

structure Trial (R G : Finset ℕ) (C : Columns F) (t : Test) : Prop where
  one : t.2.1 ∈ G
  two : t.2.2 ∈ G
  first : Present R (C t.2.1)
  last : Present R (C t.2.2)
  distinct : t.2.1 ≠ t.2.2

def Trials (R G : Finset ℕ) (C : Columns F) (xs : Schedule) :=
  ∀ t ∈ xs, Trial R G C t

def Agreed (D : Level M) (G : Finset ℕ) (C : Columns F) (p : Atlas R V A) :=
  ∀ i ∈ G, p.Agrees (D.key i) (C i)

def Known (vecs : Mem (Vector F)) (l : Log F) :=
  ∀ i ∈ l.used, l.data i = vecs i

theorem Known.none (vecs : Mem (Vector F)) : Known vecs (Log.none F) :=
  fun _ h => False.elim (notMem_empty _ h)

theorem Known.more (h : Known vecs ledger) (D : Level M) (i : ℕ) :
    Known vecs (ledger.push D (entry D vecs i)) := by
  intro k y
  rcases (Log.pushed ..).mp y with r|⟨u,v⟩
  · exact ((Log.Rises.push ..).eq _ r).trans (h _ r)
  subst k
  exact Log.contents (x₁:=entry D vecs i) (fun a => h _ a) D v

theorem Agreed.later (h : Agreed D G C p) (v : p.Next q) :
    Agreed D G C q := fun i w => (h i w).later v

theorem Table.letter (h : Table D G C vecs) (v : Agreed D G C p)
    (a : i ∈ G) (b : Present R (C i)) :
    Letter D p (entry D vecs i) (C i) :=
  ⟨h.small _ a,rfl,rfl,fun x => False.elim ((h.low _ a).not_gt x),
    fun _ => h.shown i a,b,h.pure i a,h.short i a,v i a⟩

theorem Table.ask (h : Table D G C vecs) (v : Agreed D G C p) (r : Trial R G C t)
    (l : Known vecs ledger) :
    Inquiry D p ledger (entry D vecs t.2.1) (entry D vecs t.2.2) (C t.2.1) (C t.2.2) :=
  ⟨h.letter v r.one r.first,h.letter v r.two r.last,r.distinct,
    fun a => l _ a,fun a => l _ a⟩

end Wire
end NR15.WP
