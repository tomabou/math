import FastLDMI.Maintain.Unit
import FastLDMI.Forest.View

/-! # Interpreting the forest at any subset of singleton coordinates -/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Bed V K} {L : Matrix V V K}
  {q : V → ℤ} {t : Finset V} {h : V}

def Singles (P : Input V K) (t : Finset V) := ∀ i ∈ t, P.mate i = i

omit [Fintype V] in
theorem flip_twice (q : V → ℤ) (t : Finset V) : flipPrice (flipPrice q t) t = q := by
  funext i; by_cases p : i ∈ t <;> simp [flipPrice,p]

theorem turn_nil (K V : Type) [Field K] [DecidableEq V] : turn K (∅ : Finset V) = 1 := by
  have a : changeAt (∅ : Finset V) = id := by
    funext i; cases i <;> simp [changeAt]
  rw [turn,a]; rfl

def cover (P : Input V K) (x : Bed V K) (L : Matrix V V K) (t : Finset V) :=
  P.pieces id (flipPrice x.q t) L (name x.m)

def assembly (P : Input V K) (x : Bed V K) (L : Matrix V V K) (t : Finset V) :=
  Table.join (name x.m) (cover P x L t)

namespace Surface
variable (a : Surface P All x L)

def ports : Heads (name x.m) :=
  fun j => ⟨j.val,(name_is ..).mpr (a.name_center (Span.all V) j).2⟩

@[simp] theorem hub : Port.hub a.ports = x.m := rfl

include a

omit [Fintype V] in
theorem single_at (h : V) (s : P.mate h = h) :
    OrdinaryPoint P (region All x.m (x.m h)) (x.m h) L := by
  have y := a.faces h trivial
  have e := a.single trivial s
  have k : P.mate (x.m h) = x.m h := by rw [e,s]
  refine ⟨?_,k,y.point k⟩
  intro i
  rw [e]
  exact ⟨fun p => a.isolated trivial s trivial (p.2.trans e.symm),by
    rintro rfl; exact ⟨trivial,e⟩⟩

theorem leg (t J : Finset V) :
    (assembly P x L t).legal J ↔ P.paired id J :=
  (P.paired_cut id (flipPrice x.q t) L (name x.m) (by
    intro i j e; exact name_eq.mpr (a.mates (Span.all V) i j e)) J).symm

theorem total (t : Finset V) :
    slide x.B * (assembly P x L t).map = screen L P.mat :=
  congrArg Table.map (a.weave (Span.all V))

theorem terminal (s : Singles P t) (b : Alt P.mat)
    (j : Names x.m) (k : Part (name x.m) j) (p : k.val ∈ t) :
    (cover P x L t j).SameLaw
      (Table.terminal K ((flipPrice x.q t) ∘ Subtype.val)) := by
  have d := a.single_at k.val (s _ p)
  have y : x.m k.val = j.val := congrArg Subtype.val k.property
  rw [y] at d
  exact d.law (a.child (Span.all V) j) b _

theorem full (s : Singles P t) (b : Alt P.mat) (j : Names x.m) :
    (cover P x L t j).Good (a.ports j) := by
  by_cases z : ∃ k : Part (name x.m) j, k.val ∈ t
  · obtain ⟨k,p⟩ := z
    have d := a.single_at k.val (s _ p)
    have y : x.m k.val = j.val := congrArg Subtype.val k.property
    rw [y] at d
    exact (a.terminal s b j k p).good
      (Table.terminal_good _ _ _ (fun _ => d.eq (a.child (Span.all V) j) _ _))
  have g : (flipPrice x.q t) ∘ (Subtype.val : Part (name x.m) j → V) =
      x.q ∘ Subtype.val := by
    funext i; exact if_neg (fun e => z ⟨i,e⟩)
  have e : cover P x L t j = P.pieces id x.q L (name x.m) j := by
    change P.tile Subtype.val (flipPrice x.q t) L = P.tile Subtype.val x.q L
    rw [Input.tile,Input.tile,g]
  rw [e]
  exact a.children (Span.all V) (b := a.ports) (fun _ => rfl) _

theorem commutes (s : Singles P t) (b : Alt P.mat) :
    turn K t * (assembly P x L t).map = (assembly P x L t).map * turn K t := by
  change turn K t * Bundle.weave (name x.m) (fun j => (cover P x L t j).map) = _
  change _ = Bundle.weave (name x.m) (fun j => (cover P x L t j).map) * turn K t
  rw [← weave_turn (name x.m),weave_mul,weave_mul]
  congr 1
  funext j
  by_cases e : cut (name x.m) j t = ∅
  · rw [e,turn_nil,one_mul,mul_one]
  obtain ⟨k,p⟩ := nonempty_iff_ne_empty.mpr e
  have r : (cover P x L t j).map = 1 := (a.terminal s b j k ((mem_cut _).mp p)).map
  rw [r,mul_one,one_mul]

theorem physical (s : Singles P t) (b : Alt P.mat) :
    Table.Physical (assembly P x L t) t x.B P.mat := by
  refine ⟨⟨Table.safe_join (fun j => (a.full s b j).toSafe),a.skew (Span.all V) b,?_⟩,
    ?_,a.commutes s b⟩
  · change Respects (-flipPrice (flipPrice x.q t) t) (flipPrice (flipPrice x.q t) t) x.B
    rw [flip_twice]
    exact a.allowed (Span.all V)
  rw [a.total]; exact screen_display (a.unit (Span.all V)) b

end Surface
end
end FastLDMI.Arbor
