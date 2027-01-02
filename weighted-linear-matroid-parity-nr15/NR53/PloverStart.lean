import NR53.WrenCorrect

/-! One charged tabulation of the initial selected parent at each possible group key. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
variable (p : Scanned h.beginAt s d₀ T t e j m l)
  (hx : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β)
  (lim : roots.1 ≤ w.openingRoots.card)
  (file : Filed w.guide.stage.pin a₁)
  (file' : Filed y.guide.stage.pin a₂)
  (ed : ListsAxes f₀ (allEdits w y (c.changesAt s roots)))

abbrev SeedInfo := ℕ × Mem ℕ × Mem ℕ
abbrev SavedState := TagTable × Mem ℕ × Mem ℕ

def seedState (z : SeedInfo) : SavedState :=
  (firstTags z.1,z.2.2,seedHandles z.1 z.2.1 z.2.2)

def referenceAt (a : SavedState) (labels : Mem ℕ) : MemoRef :=
  linkedMemo a.1 a.2.2 labels a.2.1

theorem fixed_referenceAt {a : X → SavedState} {b : X → Mem ℕ}
    (e : Fixed F a) (d : Fixed F b) :
    Fixed F (fun i => referenceAt (a i) (b i)) :=
  (Fixed.bit true).pair (e.snd.snd.pair (e.fst.snd.snd.pair (d.pair e.snd.fst)))

theorem seed_state_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F SeedInfo SavedState) (C : ℕ), ∀ z,
      (p.run z).1 = seedState z ∧ (p.run z).2 ≤ C*(z.1+2) := by
  let T := fun z : SeedInfo => ((z.1+2:ℕ):ℝ)
  have b : Budget T := fun _ => Nat.one_le_cast.mpr (by omega)
  have x := Fixed.var (F:=F) (X:=SeedInfo)
  have j := Fixed.var (F:=F) (X:=SeedInfo × ℕ)
  have z := (x.fst.inc (.num 2)).paid (@id SeedInfo) b
  have u := z.seq (paid_serial (n:=fun z : SeedInfo => z.1+2) b (fun _ => le_rfl))
  have t := x.fst.payTab (.num 0) (j.fst.snd.fst.get (j.fst.snd.snd.get j.snd))
    (@id SeedInfo) b (fun i => Nat.cast_le.mpr (by change i.1 ≤ i.1+2; omega))
  obtain ⟨p,C,e⟩ := (u.fst.pair (u.snd.pair u.snd)).pair ((x.snd.snd.paid _ b).pair t)
  refine ⟨p,C,fun z => ⟨(e z).1,?_⟩⟩
  exact_mod_cast (show ((p.run z).2:ℝ) ≤ C*((z.1+2:ℕ):ℝ) from (e z).2)

end NR53.Front.Look.ScanEnv
