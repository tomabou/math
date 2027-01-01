import FastLDMI.Maintain.Shorten

/-!
# Opening all expired branches in one pass

The fan is undone on the exterior, and internal entries are read
directly from the snapshot at the lower end.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {h i j : V} {L M : Matrix V V K}
  {x y : Store V K} {f : V → K}

def packet : Twig V K → Option (Store V K × (V → K))
  | .fork l g w a => if l = 0 then some (⟨w,a⟩,g) else none
  | _ => none

def below (x : Store V K) (i : V) := packet (x.nodes (x.m i))

def undo (x : Store V K) : Decision V K where
  group := x.m
  mode _ := .off
  row i := match below x i with
    | some (_,g) => -g i
    | none => 0

def scatter (x : Store V K) (i : V) := match below x i with
  | some (y,_) => y.m i
  | none => x.m i

def recover (x : Store V K) (i : V) := match below x i with
  | some (y,_) => y.nodes i
  | none => x.nodes i

/-- In a saved bed the matrix reference can be shared by different
levels. The component test is made before either matrix read. -/
def decoded (x : Bed V K) (i j : V) := if x.m i = x.m j then 0 else x.B i j

def reload (x : Store V K) : Matrix V V K :=
  Matrix.of fun i j =>
    if x.m i = x.m j then
      match below x i with
      | some (y,_) => decoded y.toBed i j
      | none => 0
    else (undo x).transformed x.B i j

def release (x : Store V K) : Store V K := ⟨⟨scatter x,x.q,reload x⟩,recover x⟩

omit [Fintype V] in
theorem Real.no_packet {C : V → Prop} {q : V → ℤ} {w : Twig V K}
    (g : Real P C h q L w) : packet w = none := by
  cases g with
  | point => rfl
  | pair => rfl
  | fork z _ => simp [packet,z.positive.ne']

omit [Fintype V] [DecidableEq V] [Field K] in
theorem below_eq (p : x.m i = x.m j) : below x i = below x j := by rw [below,below,p]

namespace Pending
variable (p : Pending P x L)
include p

theorem undo_ok : (undo x).Coherent := p.fixed

theorem closed (a : below x i = none) :
    Real P (fun j => x.m j = x.m i) (x.m i) x.q L (x.nodes (x.m i)) := by
  unfold below at a
  generalize e : x.nodes (x.m i) = w at a ⊢
  have h := p.parts _ (p.fixed i)
  rw [e] at h
  cases h with
  | closed t => exact t
  | expired => simp [packet] at a

theorem opened (a : below x i = some (y,f)) :
    ∃ M, Forest P (fun j => x.m j = x.m i) y M ∧ f (x.m i) = 1 ∧
      (∀ j, x.m j = x.m i → f j ≠ 0 → x.q (x.m i) ≤ x.q j) ∧
      (∀ j, x.m j = x.m i → x.q j = y.q j) ∧
      Retouch (fun j => x.m j = x.m i) (x.m i) f L M := by
  unfold below at a
  generalize e : x.nodes (x.m i) = w at a
  have h := p.parts _ (p.fixed i)
  rw [e] at h
  cases h with
  | closed t => rw [t.no_packet] at a; contradiction
  | @expired g b N t u z k r =>
    simp only [packet] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨N,t,u,z,k,r⟩

theorem same (i : V) : x.m (scatter x i) = x.m i := by
  rw [scatter]
  cases a : below x i with
  | none => exact p.fixed _
  | some v =>
    obtain ⟨y,f⟩ := v
    obtain ⟨_,u,_⟩ := p.opened a
    exact u.internal (i := i) rfl

theorem apart (d : x.m i ≠ x.m j) : scatter x i ≠ scatter x j :=
  fun t => d (by rw [← p.same i,t,p.same])

theorem fixed_out (i : V) : scatter x (scatter x i) = scatter x i := by
  unfold scatter
  change (match below x (scatter x i) with
    | some (w,_) => w.m (scatter x i)
    | none => x.m (scatter x i)) = scatter x i
  rw [below_eq (p.same i)]
  cases a : below x i with
  | none => exact p.same i |>.trans (by simp [scatter,a])
  | some v =>
    obtain ⟨y,f⟩ := v
    obtain ⟨_,u,_⟩ := p.opened a
    simp [scatter,a,u.fixed i rfl]

theorem local_undo : LocalTo x.m ((undo x).forward * L) :=
  p.undo_ok.localForward.mul p.block

theorem unit_out : IsUnit ((undo x).forward * L).det := by
  rw [det_mul]; exact p.undo_ok.unit.mul p.unit

theorem allowed : Respects x.q x.q (undo x).back := by
  intro i j n
  by_cases g : i = j
  · rw [g]
  have v : x.m j = i := by
    by_contra k; exact n (by simp [Decision.back,Decision.mix,undo,g,k])
  have z : (undo x).row j ≠ 0 := by
    intro t
    exact n (by simp [Decision.back,Decision.mix,g,Decision.rate,t])
  cases a : below x j with
  | none => exact (z (by simp [undo,a])).elim
  | some w =>
    obtain ⟨y,f⟩ := w
    obtain ⟨_,_,_,b,_⟩ := p.opened a
    rw [← v]
    exact b _ rfl (by simpa [undo,a] using z)

end Pending
end
end FastLDMI.Arbor
