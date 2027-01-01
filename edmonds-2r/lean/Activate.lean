import Pad

/-! # Two activation routines

The flag false requests input activation, true requests output
activation. Each activation probe is an ordinary scalar transfer.
Output activation uses the nonzero input perturbation of the manuscript. -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net
variable {I F : Type*} [Field F] [DecidableEq I] {p : Net I F}
    {S T : I → Prop} {x : I → F} {j : I} {o k : Bool} {c : F}

def Live (p : Net I F) (o : Bool) (i : I) := if o then p.Out i else p.In i
def liveSet (p : Net I F) (o : Bool) (S : I → Prop) (i : I) := S i ∧ p.Live o i

/-- When activating outputs all inputs of interest have to be live. -/
def Ready (p : Net I F) (o : Bool) (S : I → Prop) := o = true → p.Inputs S

def Target (p : Net I F) (o : Bool) (T : I → Prop) :=
  p.Inputs T ∧ (o = true → p.Outputs T)

def channel (p : Net I F) (o : Bool) (j : I) (k : Bool) : F :=
  if o then p.row j (if k then f F else e F)
  else (if k then (p.b j).2 else (p.b j).1)

theorem live_iff : p.Live o j ↔ ∃ k, p.channel o j k ≠ 0 := by
  cases o
  · change p.b j ≠ 0 ↔ _
    constructor
    · intro h
      by_contra! z
      exact h (Prod.ext (z false) (z true))
    · rintro ⟨k,h⟩ e
      cases k <;> simp [channel,e] at h
  · change p.row j ≠ 0 ↔ _
    constructor
    · intro h
      by_contra! z
      have a : p.row j (e F) = 0 := z false
      have b : p.row j (f F) = 0 := z true
      apply h
      apply LinearMap.ext
      intro v
      rw [coordinates v,map_add,map_smul,map_smul,a,b]
      simp
    · rintro ⟨k,h⟩ e
      simp [channel,e] at h

def probe (p : Net I F) (o : Bool) (j : I) (k : Bool) (c : F) : Net I F :=
  if o then
    { p with b := p.b + c • p.C (ins j (if k then f F else e F)) }
  else
    { p with a := (if k then LinearMap.snd F F F else LinearMap.fst F F F) ∘ₗ pr j ∘ₗ p.C }

/-- A perturbed scalar probe is exactly a nonzero multiple of
the prospective coordinate of the activated terminal. -/
theorem probe_test (zero : ¬ p.N T) (on : On T x)
    (absent : ¬ p.Live o j) (k : Bool) (hc : c ≠ 0) :
    (p.probe o j k c).ScalarTest x ↔ p.OK x ∧ (p.move x).channel o j k ≠ 0 := by
  have den : (p.probe o j k c).OK x = p.OK x := by cases o <;> rfl
  rw [ScalarTest,den]
  by_cases ok : p.OK x
  · simp only [ok,true_and]
    cases o
    · have a : p.b j = 0 := not_ne_iff.mp absent
      have h : (p.move x).b j = p.C (p.R x p.b) j := by
        change p.b j + _ = _
        rw [a,zero_add]
      rw [channel,h]
      cases k <;> rfl
    · have a : p.row j = 0 := not_ne_iff.mp absent
      let u := if k then f F else e F
      change p.a (p.R x (p.b + c • p.C (ins j u))) ≠ 0 ↔ (p.move x).row j u ≠ 0
      rw [map_add,map_smul,map_add,map_smul,← h,p.vanishes zero on ok,
        move_row ok,a,LinearMap.zero_apply,zero_add,zero_add,smul_eq_mul]
      simp [hc]
  · simp [ok]

theorem restricted_target (ready : p.Ready o S) : p.Target o (p.liveSet o S) := by
  constructor
  · intro i hi
    cases o
    · exact hi.2
    · exact ready rfl i hi.1
  · rintro rfl i hi
    exact hi.2

variable [Fintype I] [Infinite F]

omit [DecidableEq I] in
theorem perturb (inp : p.Inputs T) (v : Space I F) :
    ∃ c : F, c ≠ 0 ∧ ∀ i, T i → p.b i + c • v i ≠ 0 := by
  have h : ∀ᶠ c : F in cofinite, ∀ i, T i → p.b i + c • v i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : T i
    · have a : p.b i + (0 : F) • v i ≠ 0 := by
        simpa using (show p.b i ≠ 0 from inp i hi)
      exact (((Line.const (p.b i)).add
        (Line.scale RAt.param (Line.const (v i)))).nz a).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ t => (hi t).elim
  exact ((eventually_cofinite_ne _).and h).exists

/-- All probes are legal calls to the next routine. -/
def Legal (p : Net I F) (o : Bool) (S : I → Prop) (j : I) (k : Bool) (c : F) :=
  c ≠ 0 ∧ (p.probe o j k c).Target o (p.liveSet o S)

theorem legal_probe (ready : p.Ready o S) (j : I) (k : Bool) :
    ∃ c : F, p.Legal o S j k c := by
  have h := restricted_target ready
  cases o
  · exact ⟨1,one_ne_zero,h.1,fun he => by contradiction⟩
  · obtain ⟨c,hc,b⟩ := perturb h.1 (p.C (ins j (if k then f F else e F)))
    exact ⟨c,hc,b,h.2⟩

omit [Infinite F] in
theorem live_witness (n : p.N T) (o : Bool) :
    ∃ j, T j ∧ p.Live o j := by
  by_contra! h
  obtain ⟨x,on,ok,hn⟩ := n
  cases o
  · exact hn (h_zero_input on h)
  · exact hn (h_zero_output on ok h)

theorem probe_necessary (n : p.N S) (zero : ¬ p.N (p.liveSet o S)) :
    ∃ j k, S j ∧ ¬ p.Live o j ∧
      ∀ c : F, c ≠ 0 → (p.probe o j k c).N (p.liveSet o S) := by
  obtain ⟨x,y,sx,ok,sy,test⟩ := split_active n zero
  obtain ⟨j,⟨sj,nj⟩,live⟩ := live_witness ⟨y,sy,test⟩ o
  have absent : ¬ p.Live o j := fun h => nj ⟨sj,h⟩
  obtain ⟨k,nz⟩ := live_iff.mp live
  exact ⟨j,k,sj,absent,fun _ hc =>
    ⟨x,sx,(probe_test zero sx absent k hc).mpr ⟨ok,nz⟩⟩⟩

/-- Keep both terminals wherever they were present. -/
def Retain (p q : Net I F) :=
  (∀ i, p.In i → q.In i) ∧ (∀ i, p.Out i → q.Out i)

omit [Infinite F] in
theorem retain_line (p : Net I F) (x : I → F) :
    ∀ᶠ t : F in cofinite, Retain p (p.move (t • x)) := by
  have ok : p.OK (0 + (0 : F) • x) := by simp
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    by_cases hi : p.In i
    · have nz : (p.move (0 + (0 : F) • x)).b i ≠ 0 := by simpa using (show p.b i ≠ 0 from hi)
      filter_upwards [(b_line ok i).nz nz] with t h
      rw [zero_add] at h
      exact fun _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  · apply eventually_all.mpr
    intro i
    by_cases hi : p.Out i
    · have nz : (p.move (0 + (0 : F) • x)).row i ≠ 0 := by simpa using (show p.row i ≠ 0 from hi)
      filter_upwards [(row_line ok i).nz nz] with t h
      rw [zero_add] at h
      exact fun _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim

theorem probe_success (zero : ¬ p.N (p.liveSet o S)) (absent : ¬ p.Live o j)
    (hc : c ≠ 0) (sx : On (p.liveSet o S) x)
    (test : (p.probe o j k c).ScalarTest x) :
    ∃ t : F, On (p.liveSet o S) (t • x) ∧ p.OK (t • x) ∧ p.h (t • x) = 0 ∧
      Retain p (p.move (t • x)) ∧ (p.move (t • x)).Live o j ∧
      (p.N S ↔ (p.move (t • x)).N S) := by
  let r := p.probe o j k c
  have h : r.ScalarTest (0 + (1 : F) • x) := by simpa using test
  obtain ⟨t,ht,hr⟩ := ((r.open_scalar 0 x 1 h).and (p.retain_line x)).exists
  rw [zero_add] at ht
  have on := sx.smul t
  obtain ⟨ok,nz⟩ := (probe_test zero on absent k hc).mp ht
  exact ⟨t,on,ok,p.vanishes zero on ok,hr,live_iff.mpr ⟨k,nz⟩,
    move_correct (fun _ h => h.1) zero on ok⟩

end SymbolicRank.Net

