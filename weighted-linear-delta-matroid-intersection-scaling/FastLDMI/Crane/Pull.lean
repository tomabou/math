import FastLDMI.Crane.Wired
import FastLDMI.Gale.Calm

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


def pull (S : Slots U) (l : List U) (u : Finset (V l)) :=
  univ.filter fun i => inl i ∈ u ∧ S.hub i ≠ i

def decode (S : Slots U) (h : U) (l : List U) (u : Finset (V l)) :=
  (way S h).top (pull S l u)

@[simp] theorem pull_mem : i ∈ pull S l u ↔ inl i ∈ u ∧ S.hub i ≠ i := by simp [pull]

theorem only_pull (S : Slots U) (l : List U) (u : Finset (V l)) :
    Only S (pull S l u) := fun _ m => (pull_mem.mp m).2

theorem no_terms {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    {A : Matrix V₀ V₀ K} {Z : Finset V₀} (f₀ g₀ : V₀ → K) (e : Reg A Z) :
    Reg (Port.probes A f₀ g₀) ((∅ : Finset Bool).disjSum Z) := by
  have eq : Z.image (@inr Bool _) = (∅ : Finset Bool).disjSum Z := by
    ext v;cases v <;> simp
  rw [← eq,reg_image (A:=fun i j => -A i j) inr_injective (fun _ _ _ _ => rfl)]
  intro x u
  apply e x
  refine ⟨u.1,fun i m => ?_⟩
  simpa [mv] using u.2 _ m

include w t

theorem packed (s : Gale.Shape (hub S l) u) :
    Port.Distinct (hub S l) (native l (pull S l u)) ∧ sets S l (pull S l u) = u := by
  have a := s.pack (Plan.fixed (w:=w) (t:=t))
  have z : Gale.arms (hub S l) u = native l (pull S l u) := by
    ext b; rcases b with i|y
    · simp only [Gale.arms,mem_filter,ne_eq,Plan.native (w:=w) (t:=t)]
      simp [native]
    simp [Gale.arms,native]
  rw [z] at a
  exact a

theorem pull_sets (b : Only S d) : pull S l (sets S l d) = d := by
  ext i
  rw [pull_mem,sets,Port.spread_mem]
  constructor
  · rintro ⟨(⟨j,m,e⟩|m),n⟩
    · exact (n ((Plan.native (w:=w) (t:=t)).mp
        (by rw [← e,Plan.fixed (w:=w) (t:=t)]))).elim
    simpa [native] using m
  intro m
  exact ⟨.inr (mem_image_of_mem _ m),b i m⟩

theorem project (s : Gale.Shape (hub S l) u) (g : U → K) :
    KernelTest (form l r B) u (lift l f) (lift l g) ↔
    (way S h).Prefix (pull S l u) ∧ S.Success B f (decode S h l u) g := by
  obtain ⟨b,c⟩ := packed (w:=w) (t:=t) s
  have e := probe (w:=w) (t:=t) (only_pull S l u) g
  rw [and_iff_right b,c] at e
  exact e

theorem calm : Gale.Calm (hub S l) (form l r B) univ := by
  refine ⟨Plan.fixed (w:=w) (t:=t),alt_form l r w.alt,fun _ _ _ _ => mem_univ _,?_⟩
  intro u _ s v
  obtain ⟨b,c⟩ := packed (w:=w) (t:=t) s
  have e := wired (w:=w) (t:=t) (only_pull S l u) ∅ f
  rw [Port.pack_probes (hub S l),Port.packed,and_iff_right b] at e
  have j : Reg (Port.probes (form l r B) (lift l f) (lift l f))
      ((∅ : Finset Bool).disjSum (sets S l (pull S l u))) := by
    rw [c];exact no_terms _ _ v
  obtain ⟨m,n⟩ := Drift.interior _ _ _ _ _ (e.mp j).2
  have z := w.strict _ ⟨by rw [w.all];exact subset_univ _,m⟩ n
  have y : pull S l u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i mi
    obtain ⟨k,hk,_⟩ := Track.top_exists mi (way S h)
    rw [z] at hk
    exact notMem_empty _ hk
  rw [← c,y]
  simp [sets,native,Port.spread]

end
end FastLDMI.Crane
