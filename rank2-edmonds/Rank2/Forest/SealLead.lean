import Rank2.Forest.SealScan
import Rank2.Forest.LeadHit

/-! A retained connected defect can select its own point or an
edge on a changed part of the path. The list has length at most
four times the component size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit.Seal
open Internal Run

variable {m : ℕ} {J U K V : Type} [Field K] [DecidableEq K]
    {S D : Support m} {T : Tree S}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {P : Palette m U V K} {ρ : J → U}
    {A : Wire} {z : Sample A m J} {x : A K} {g : Gauge K} {w h : ℕ}

def choose (T : Tree S) (z : Sample A m J) : Seal S J → Select A (Guide m J)
  | .two _ _ c d _ _ =>
    (Flow.choose z.flag (Target.basic T c ++ Target.basic T d)).bind
      fun t => .label t.guide
  | .self i c d _ => .label ⟨i,i,three c d⟩
  | .locked _ E c _ i j u _ _ _ =>
    (Flow.choose z.flag (⟨i,j,c,u⟩ :: Target.basic E c)).bind fun t => .label t.guide

theorem searched {l : List (Target m J)} (hz : z.Ready g x a C R w h)
    (hf : ∃ t ∈ l, t.fails a C R) :
    Selects g (Flow.choose z.flag l) x (fun t => t ∈ l ∧ t.fails a C R)
      (l.length*(Sample.work w+1)) (Sample.peak h) :=
  Selects.pick (fun t : Target m J =>
    Tag.coeff a C (actual R t.c) t.i t.j t.tag ≠ 0) (fun t _ => Sample.flag_ok hz t) hf

theorem chosen {s : Seal S J}
    (hd : Inside S D) (hl : Live D b) (ho : T.Oriented P.C b)
    (hρ : ∀ j, actual R j = Duo.probe P (ρ j))
    (he : Clear P.read (guards ρ s))
    (hz : z.Ready g x (T.predicted P.C b) P.C R w h) :
    Selects g (choose T z s) x (Directs D T P.C b R) (scanW (count S) w)
      (Sample.peak h) := by
  have hv : Live S b := fun i hi => hl _ (hd i hi)
  cases s with
  | two p q c d hp hq =>
    simp only [guards,clear_cons,Test.value_single,minor_value,← hρ] at he
    have hh := Target.two_fail hp hq he.1 hv ho
    refine ((searched hz hh).map ?_).weaken ?_ le_rfl
    · rintro r ⟨hr,hf⟩
      rcases List.mem_append.mp hr with hr|hr <;> exact Target.directs hd (Target.basic_on hr) hf
    · rw [List.length_append,Target.basic_length,Target.basic_length]
      unfold scanW
      ring_nf
      omega
  | self i c d hi =>
    simp only [guards,clear_cons,Test.value_single,outward_a,← hρ] at he
    exact Selects.label (direct_self (c := c) (d := d) hd hl ho hi ⟨false,true,he.1⟩)
  | locked W E c a i j u hw hi hj =>
    rw [guards,clear_cons] at he
    obtain ⟨hl',ho'⟩ := tie_safe he.2
    have hb := (bad_iff _ _ ho' hi hj).mp he.1
    rw [← hρ] at hl' ho' hb
    have ha := fun k hk => (T.active ho hv k hk).1
    let t₀ : Target m J := ⟨i,j,c,u⟩
    have ht : t₀.On W := ⟨hi,hj⟩
    have hh := Target.locked_fail hw ha hl' ho' ht hb
    refine ((searched hz hh).map ?_).weaken ?_ le_rfl
    · rintro r ⟨hr,hf⟩
      refine Target.directs hd (Target.On.mono ?_ hw) hf
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ht
      · exact Target.basic_on hr
    · rw [List.length_cons,Target.basic_length]
      have := pos hi
      have := size_mono hw
      exact Nat.mul_le_mul_right _ (by omega)

end Rank2.Forest.Circuit.Seal
