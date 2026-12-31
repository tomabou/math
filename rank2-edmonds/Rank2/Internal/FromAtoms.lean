import Rank2.Internal.TestLeaves

/-! First check every pair of supplied tree edges. Any violation is
already a four-slot witness. Then decompose and invoke the atomic
solver on the surviving labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Prepared Rect Bridge
open Forest (Tree)

variable {K : Type} [Field K] [DecidableEq K] {m d h k r w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}
    {P Q : ℕ[X]} {q : Pool d m} {ws : ℕ → ℕ} {need : Bool} {solver : Solver d m}

def Uniform (need : Bool) (solver : Solver d m) (w : ℕ) (Q : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (c h : ℕ)
    (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (C : Mid m K) (b : Right m K),
    Stage.Alphabet g c z → Small g h a → Small g h C → Small g h b →
    a = T.predicted C b → Safe T C b →
    Yields g solver (z,T.parent,a,C,b) (RightAnswer need a C b) w (Q.eval (c+h+d+m))

def UniformSpeed (need : Bool) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Solver d m) (w : ℕ),
      Uniform need q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

def fromAtoms (q : Pool d m) (zero : Fin m) (hd : 6 ≤ d) : Solver d m :=
  .keep (prep d m) (Frag.seek (trial hd) (give hd)
    (.keep (partition d zero) (testLeaves q zero)))

def fromW (m r : ℕ) :=
  prepW m + ((m*m)*(Read.detectW 4 42+1) +
    (Read.produceW m 4 42+(partitionW m+leavesW m r)))

def fromH (P : ℕ[X]) (m d c h : ℕ) :=
  let t := h+c+2
  max t (max (Read.detectH 4 t) (max (Read.produceH 4 t)
    (max (partitionH t) (leafH P m t d))))

theorem fromAtoms_ok (hq : ∀ k hk, AtomCorrect need (q k hk) (ws k) P)
    (hd : 6 ≤ d) (hz : zero.val = 0)
    (hw : ∀ k ≤ m, leafW m k ws ≤ (1+k)*r)
    (hQ : ∀ c h, fromH P m d c h ≤ Q.eval (c+h+d+m)) :
    Uniform need (fromAtoms q zero hd) (fromW m r) Q := by
  intro K _ _ g c h z T a C b hZ ha hC hb he hs
  have hp := valid T hZ ha hC hb
  have pr := prep_ok z T (ha.mono (by omega : h ≤ h+c+2))
    (hC.mono (by omega)) (hb.mono (by omega)) hp.wide
  let R := max (Read.detectH 4 (h+c+2)) (max (Read.produceH 4 (h+c+2))
    (max (partitionH (h+c+2)) (leafH P m (h+c+2) d)))
  let W := Read.produceW m 4 42+(partitionW m+leavesW m r)
  have ht (p) := (trial_ok hp hd p).weaken le_rfl
    (show Read.detectH 4 (h+c+2) ≤ R from le_max_left ..)
  have hg (p) (hf : fail T a C b p) : Yields g (give hd p) (packet z T a C b)
      (RightAnswer need a C b) W R := by
    obtain ⟨⟨s,v⟩,hx,hv⟩ := give_ok hp hd p hf
    exact ⟨_,hx.weaken (Nat.le_add_right ..) (le_max_of_le_right (le_max_left ..)),
      of_witness hv need⟩
  have hr (hn : ∀ p, ¬fail T a C b p) :
      Yields g (.keep (partition d zero) (testLeaves q zero)) (packet z T a C b)
        (RightAnswer need a C b) W R := by
    have hc : Clean T a C b := fun i j => not_not.mp (hn (i,j))
    have ha' : Active a b (Support.all m) := by rw [he]; exact T.active hs.edges hs.live
    obtain ⟨p,σ,f,l,hz',ho,hL,ht'⟩ := partition_ok hp hc.local ha' hs he hz
    have hl := testLeaves_ok hq hd hp hc.local ha' ho hL hw
    subst zero
    exact (Yields.keep ht' hl).weaken (Nat.le_add_left ..)
      (le_max_of_le_right (le_max_right ..))
  have hm := Yields.seek ht hg hr
  rw [Fintype.card_prod,Fintype.card_fin] at hm
  exact (Yields.keep pr hm).weaken le_rfl (hQ c h)

theorem Uniform.witness (h : Uniform true solver w Q) : WitnessCorrect solver w Q := by
  intro K _ _ g c h' z T a C b hz ha hC hb he hs
  obtain ⟨⟨s,v⟩,hc,hr⟩ := h K g c h' z T a C b hz ha hC hb he hs
  exact ⟨s,v,hc,hr.witness⟩

theorem Uniform.decision (h : Uniform need solver w Q) :
    Decision.Correct (.seq solver .fst) w Q := by
  intro K _ _ g c h' z T a C b hz ha hC hb he hs
  obtain ⟨⟨s,v⟩,hc,hr⟩ := h K g c h' z T a C b hz ha hC hb he hs
  exact ⟨s,hc.left.run,by rw [← he]; exact hr.decision⟩

end Rank2.Internal.Cut

