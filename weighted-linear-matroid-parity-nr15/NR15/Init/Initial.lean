import NR15.Init.Open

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


def aliases (n : ℕ) (marks : Mem ℕ) := tab 0 n marks
def init (cfg : Back.Settings F X) (marks : Mem ℕ) : Front.State F X :=
  (cfg.2.1,WP.Union.start (aliases cfg.high marks),cfg.files)

theorem listed_low (w : Stock M marks tips) (J : Zone D X) (h : i < J.top.cut) :
    seed (aliases J.cfg.high marks) i = M.old i := by
  rw [J.high,← w.keys,seed,aliases,tab_in _ _ h];rfl

theorem listed_new (w : Stock M marks tips) (J : Zone D X) (h : i ∉ listed J) :
    seed (aliases J.cfg.high marks) i = i := by
  rcases lt_or_ge i J.top.cut with a|a
  · rw [listed_low w J a,w.gen.unmarked _ (fun z => h (listed_iff.mpr ⟨z,a⟩))]
  rw [J.high,seed,aliases,tab_out _ _ a,ite_eq_left rfl]

theorem list_closed (h : i ∈ listed J) : M.old i ∈ listed J :=
  listed_iff.mpr ⟨M.heads.mem _ (listed_iff.mp h).1,
    (M.heads.low _ (listed_iff.mp h).1).trans_lt (listed_iff.mp h).2⟩

theorem labels (J : Zone D X) (marks : Mem ℕ) :
    minId (init J.cfg marks) = seed (aliases J.cfg.high marks) := WP.Union.lead_start _ _

theorem first_fit (w : Stock M marks tips) (e : Installed J sens tips) :
    Fit (book w e) (init J.cfg marks) := by
  have q : (book w e).count < 2^Front.depth (init J.cfg marks) := by
    change M.tickets < 2^J.cfg.tall
    rw [J.height];exact M.ordered.trans_lt M.heap
  refine ⟨rfl,rfl,WP.Union.valid_start q ?_ ?_,?_,?_,?_⟩
  · intro i _
    by_cases h : i ∈ listed J
    · rw [listed_low w J (listed_iff.mp h).2]
      exact M.heads.low _ (listed_iff.mp h).1
    rw [listed_new w J h]
  · intro i _
    by_cases h : i ∈ listed J
    · rw [listed_low w J (listed_iff.mp h).2,listed_low w J (listed_iff.mp (list_closed h)).2]
      exact M.heads.fixed _ (listed_iff.mp h).1
    rw [listed_new w J h,listed_new w J h]
  · intro i h
    rw [labels,listed_low w J (listed_iff.mp h).2]
    exact list_closed h
  · intro i _ h
    rw [labels,listed_new w J h]
  · intro i h l
    rw [(mat w e).hi] at l
    have v := list_closed ((listed_iff (J:=J)).mpr ⟨h,l⟩)
    rw [(mat w e).old,labels,listed_low w J l,listed_low w J (listed_iff.mp v).2,M.heads.fixed _ h]

theorem first_board (w : Stock M marks tips) (e : Installed J sens tips) :
    Pass.Board J (book w e) (init J.cfg marks) (Log.none F) := by
  refine ⟨mat w e,first_fit w e,?_,fun _ h => False.elim (notMem_empty _ h),?_⟩
  · exact fun _ => ⟨fun h => False.elim (notMem_empty _ h),
      fun ⟨l,h⟩ => False.elim ((listed_iff.mp h).2.not_ge l)⟩
  intro i h l _
  change name (J.cfg.files i).1 = _
  rw [e.code h,ite_eq_right l.not_gt];rfl

theorem first_sync (w : Stock M marks tips) (e : Installed J sens tips)
    (v : Original M p) : Sync (book w e) (init J.cfg marks) p := by
  refine ⟨first_fit w e,?_,?_⟩
  · intro i h
    rw [tag h]
    exact p.agrees (listed_iff.mp h).1
  intro i h
  rw [tag ((first_fit w e).present i h),tag h,labels,listed_low w J (listed_iff.mp h).2,v.key]
  exact M.heads.fixed _ (listed_iff.mp h).1

end Wire
end NR15.WP
