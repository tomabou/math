import Rank2.Forest.Sample

/-! Compile a retained obstruction into a guide for a component.
The cost is linear in the current component, with no scan over input
columns other than the at-most-two named by the obstruction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit.Seal
open Internal Run

variable {m : ℕ} {J U K V : Type} [Field K] {S D : Support m} {T : Tree S}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {P : Palette m U V K} {ρ : J → U}
    {A B : Wire} {z : Sample A m J} {k : Guide m J → Code A B}
    {x : A K} {g : Gauge K} {v w h t : ℕ} {Q : B K → Prop}

def scan (T : Tree S) (z : Sample A m J) (k : Guide m J → Code A B)
    (fallback : Code A B) : Seal S J → Code A B
  | .two _ _ c d _ _ =>
    Branch.pick z.flag (Target.basic T c ++ Target.basic T d) (fun t => k t.guide) fallback
  | .self i c d _ => k ⟨i,i,three c d⟩
  | .locked _ E c _ i j u _ _ _ =>
    Branch.pick z.flag (⟨i,j,c,u⟩ :: Target.basic E c) (fun t => k t.guide) fallback

def scanW (n w : ℕ) := 4*n*(Sample.work w+1)

theorem scan_runs [DecidableEq K] (fallback : Code A B) {s : Seal S J}
    (hd : Inside S D) (hl : Live D b) (ho : T.Oriented P.C b)
    (hρ : ∀ j, actual R j = Duo.probe P (ρ j))
    (he : Clear P.read (guards ρ s))
    (hz : z.Ready g x (T.predicted P.C b) P.C R w h)
    (hk : ∀ G, Directs D T P.C b R G → Runs g (k G) x Q v t) :
    Runs g (scan T z k fallback s) x Q (scanW (count S) w+v) (max (Sample.peak h) t) := by
  have hv : Live S b := fun i hi => hl _ (hd i hi)
  cases s with
  | two p q c d hp hq =>
    simp only [guards,clear_cons,Test.value_single,minor_value,← hρ] at he
    have hh := Target.two_fail hp hq he.1 hv ho
    refine (Sample.search (v := v) (k := fun t => k t.guide) hz fallback hh ?_).weaken ?_ le_rfl
    · intro r hr hf
      apply hk
      rcases List.mem_append.mp hr with hr|hr <;> exact Target.directs hd (Target.basic_on hr) hf
    · rw [List.length_append,Target.basic_length,Target.basic_length]
      unfold scanW
      ring_nf
      omega
  | self i c d hi =>
    simp only [guards,clear_cons,Test.value_single,outward_a,← hρ] at he
    exact (hk _ (direct_self (c := c) (d := d) hd hl ho hi ⟨false,true,he.1⟩)).weaken
      (Nat.le_add_left ..) (le_max_right ..)
  | locked W E c a i j u hw hi hj =>
    rw [guards,clear_cons] at he
    obtain ⟨hl',ho'⟩ := tie_safe he.2
    have hb := (bad_iff _ _ ho' hi hj).mp he.1
    rw [← hρ] at hl' ho' hb
    have ha := fun k hk => (T.active ho hv k hk).1
    let t₀ : Target m J := ⟨i,j,c,u⟩
    have ht : t₀.On W := ⟨hi,hj⟩
    have hh := Target.locked_fail hw ha hl' ho' ht hb
    refine (Sample.search (v := v) (k := fun t => k t.guide) hz fallback hh ?_).weaken ?_ le_rfl
    · intro r hr hf
      apply hk
      refine Target.directs hd (Target.On.mono ?_ hw) hf
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ht
      · exact Target.basic_on hr
    · rw [List.length_cons,Target.basic_length]
      have := pos hi
      have := size_mono hw
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end Rank2.Forest.Circuit.Seal
