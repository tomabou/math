import Rank2.Forest.Boolean
import Rank2.Forest.UpdateCode

/-! The frame update has a uniform output shape. A paid incidence
table communicates the chosen labels to other program fragments.
The cost of this table is absorbed by the update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run
open scoped Classical

abbrev Cells (I J : Type) := I × (J ⊕ I)
abbrev Flags (I J : Type) := Table (Cells I J) Flag
abbrev Packet (I J : Type) := Both (Flags I J) (State I J)

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A : Wire} {x : A K} {g : Gauge K} {h w : ℕ}
    {F : Data I J K}

def pattern (L : Labels I J) (i : Cells I J) := decide (L i.1 = i.2)

omit [Online.Address I] [Online.Address J] [Fintype I] [Fintype J] in
theorem pattern_injective : Function.Injective (pattern (I := I) (J := J)) := by
  intro L L' he
  funext i
  have hh := congrFun he (i,L' i)
  simpa [pattern] using hh

def report (L : Labels I J) : Code (Context A I J) (Packet I J) :=
  .pair (.tab fun i => .flag (pattern L i)) .snd

def cell (i : I) (j : J ⊕ I) : Code (Packet I J) Flag := .atIdx .fst (i,j)

def marked (i : I) : Select (Packet I J) (J ⊕ I) :=
  (Flow.first (cell i) (Online.ordered Finset.univ)).bind fun j =>
    Flow.label (j.getD (Sum.inr i))

def rows : Select (Packet I J) (Labels I J) :=
  Flow.collect fun i => marked i

def decode : Flow (Packet I J) (fun _ : Labels I J => State I J) :=
  rows.bind fun L => .send L .snd

def packet (F : Data I J K) : Packet I J K := (pattern F.labels,state F)

omit [Online.Address I] [Online.Address J] in
theorem report_meets (x : A K) (F : Data I J K) (g : Gauge K) :
    Meets ((report F.labels).run (height g) (x,state F)) (packet F)
      (Fintype.card (Cells I J)*3) 0 := by
  refine pair_meets (w' := 0) (b := 0) (b' := 0) ?_ ⟨rfl,le_rfl,le_rfl⟩
  exact Code.tab_meets (w := 1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)

theorem decode_ok (F : Data I J K) (g : Gauge K) :
    Arrives g decode (packet F) (fun L y => L = F.labels ∧ y = state F)
      (Fintype.card (Cells I J)*3) 0 := by
  have ht : Meets ((Code.fst (A := Flags I J) (B := State I J)).run (height g) (packet F))
      (pattern F.labels) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he (i : I) :
      Selects g (marked i) (packet F)
        (fun j => j = F.labels i) (Fintype.card (J ⊕ I)*3) 0 := by
    have hc := Selects.first (g:=g) (a:=packet F) (q:=cell i)
      (F:=fun j => pattern F.labels (i,j)) (l:=Online.ordered Finset.univ)
      (fun j _ => Code.atIdx_meets (i,j) ht)
    rw [Online.length_ordered,Finset.card_univ] at hc
    unfold marked
    refine hc.map ?_
    rintro (_|j) hj
    · have hn := hj (F.labels i) (by simp)
      simp [pattern] at hn
    exact (of_decide_eq_true hj.2).symm
  have hh := Selects.collect (F:=fun i => marked i)
    (U:=fun i j => j = F.labels i) (v:=fun _ => Fintype.card (J ⊕ I)*3) he
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,←mul_assoc,
    ← Fintype.card_prod] at hh
  unfold decode rows
  refine Arrives.bind (v:=0) (b:=0) hh ?_
  rintro L _ ⟨hL,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨funext hL,rfl⟩

variable {M : Matrix I J K} {m : Bank A I J} {R : Input A I J}
    {W : Matrix I Unit K} {U : Matrix Unit J K}
    {a : Bank A I Unit} {u : Bank A Unit J}

def pulse (m : Bank A I J) (R : Input A I J) (L : Labels I J)
    (a : Bank A I Unit) (u : Bank A Unit J) :
    Flow A (fun _ : Labels I J => State I J) :=
  .after (updateCode m R L a u report) decode

def pulseW (n j : ℕ) := 40006*(n+1)*(n+j+2)

def Produced (L : Labels I J) (M : Matrix I J K) (L' : Labels I J)
    (y : State I J K) :=
  ∃ G, Valid M G ∧ Full G ∧ Changes L G.labels 3 ∧ L' = G.labels ∧ y = state G

theorem pulsed (hv : Valid M F) (hf : Full F)
    (hr : Ready g R x F 4 h) (hm : Delivers g m x M 4 h)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) (hh : 2 ≤ h) :
    Arrives g (pulse m R F.labels a u) x (Produced F.labels (M+W*U))
      (pulseW (Fintype.card I) (Fintype.card J)) (updateH (Fintype.card I) h) := by
  have hp := update_runs (k := report) (P := fun y =>
      ∃ G, Valid (M+W*U) G ∧ Full G ∧ Changes F.labels G.labels 3 ∧ y = packet G)
    hv hf hr hm ha hu hh
    (fun G hg hG hc _ => ⟨packet G, report_meets x G g,G,hg,hG,hc,rfl⟩)
  obtain ⟨_,he,G,hg,hG,hc,rfl⟩ := hp
  have ht := Arrives.after he ((decode_ok G g).change
      (Q := Produced F.labels (M+W*U)) (fun i y hi => ⟨G,hg,hG,hc,hi⟩))
  rw [Nat.max_zero,Nat.max_zero] at ht
  refine ht.weaken ?_ le_rfl
  rw [show Fintype.card (Cells I J) = Fintype.card I*(Fintype.card J+Fintype.card I)
    by simp only [Cells,Fintype.card_prod,Fintype.card_sum]]
  unfold pulseW updateW
  ring_nf
  omega

end Rank2.Forest.Frame.Program
