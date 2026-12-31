import Rank2.Forest.ExposureSettle
import Rank2.Forest.ExposureGeneric

/-! Once specialization is complete, the supported six-site chart
is frozen in the precise sense needed for the geometric arguments. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}


variable {a₀ : Left m K} {b₀ : Right m K} {C₀ : Mid m K}

def Keeps (a₀ : Left m K) (C₀ : Mid m K) (b₀ : Right m K)
    (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ ⦃s : Slot m⦄, Slot.read a₀ C₀ b₀ s ≠ 0 → Slot.read a C b s ≠ 0

def Stays (a₀ : Left m K) (C₀ : Mid m K) (b₀ : Right m K)
    (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ {L : Type} [Field L] (f : K →+* L) {x : Fin m → L} {S : Mid m L}
    {s : Slot m}, Resolves (C₀.map f) (scales x) S →
    Slot.read (moveL (C₀.map f) S (a₀.map f)) (advance (C₀.map f) S)
      (moveR (C₀.map f) S (b₀.map f)) s ≠ 0 → Slot.read a C b s ≠ 0

structure Mature (a₀ : Left m K) (C₀ : Mid m K) (b₀ : Right m K)
    (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  base : Base a₀ C₀ b₀
  plateau : Static a C b
  keeps : Keeps a₀ C₀ b₀ a C b
  stays : Stays a₀ C₀ b₀ a C b

theorem Keeps.active (h : Keeps a₀ C₀ b₀ a C b) (ha : Active a₀ b₀ (Support.all m)) :
    Active a b (Support.all m) := by
  intro i hi
  constructor
  · intro he
    apply (ha i hi).1
    ext p q
    by_contra hn
    exact h (s := .left i q) hn (congrFun (congrFun he ()) q)
  · intro he
    apply (ha i hi).2
    ext p q
    by_contra hn
    exact h (s := .right i p) hn (congrFun (congrFun he p) ())

theorem Base.frozen (hb : Base a C b) (hs : Stays a C b a C b) : Frozen a C b := by
  intro L _ f x S F G hr hf i j hn
  constructor
  · by_contra he
    rw [←hf.hit _ rfl rfl] at he
    rw [←hb.hit] at hn
    exact hs f (s := .edge i j) hr he hn
  · intro hd
    by_contra he
    have hl := (hb.zero.extend_shift le_rfl f (Plain.global x) hr 0).local_conditions
    obtain ⟨p,q,hp⟩ := (Plain.mark_iff hf hl i j).mp he
    have hz := hs f (s := .mark i j p q) hr hp
    exact (Plain.mark_iff (hb.local_.framed hb.active) hb.local_ i j).mpr ⟨p,q,hz⟩ hd

theorem Settles.mature {z : Universe m → K} (h : Settles a₀ C₀ b₀ a C b ∅)
    (hz : Function.Injective z) (hb : Base a₀ C₀ b₀)
    (hv : Vanishes a C b (Support.all m) 0) : Mature a₀ C₀ b₀ a C b := by
  have hk : Keeps a₀ C₀ b₀ a C b := fun _ => h.keep
  have hb' : Base a C b := ⟨hv,hk.active hb.active⟩
  have hs : Stays a C b a C b :=
    fun f _ _ s hr he => (h.self s (.at_shift f hz hr he)).done
  exact ⟨hb,⟨hb',hb'.frozen hs⟩,hk,fun f _ _ _ => h.shift hz f⟩

end Rank2.Expose

