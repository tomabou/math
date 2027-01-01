import RBranches
import ULoop

/-! # Realizing tabulation by single-element writes -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E D A : Type} {γ : Env E} {δ : Env D} {σ : D → E}
    {X : E → Type} {n : E → ℕ} {R : ∀ w, Image (X w)}

/-- A buffer is an actual array, even at length zero. -/
structure buffer {n : ℕ} (R : Image A) (v : Vector A n) (d : Word) : Prop where
  size : d.data.size = n
  read : ∀ j : Fin n, R v[j.val] (d.atIdx j.val)
  tag : d = .vec d.data

namespace Reads
variable {v : ∀ w, Vector (X w) (n w)}

def empty (cap : E → ℕ) :
    Reads γ (fun w => buffer (R w) (Vector.emptyWithCapacity (cap w))) :=
  ⟨.empty,fun _ => ⟨rfl,fun j => Fin.elim0 j,rfl⟩⟩

def size (hv : Reads γ (fun w => buffer (R w) (v w))) : Num γ n := by
  obtain ⟨a,h⟩ := hv
  exact ⟨.apply .size a .arg,fun i => congrArg Word.num (h i).1⟩

def push {x : ∀ w, X w} (hv : Reads γ (fun w => buffer (R w) (v w)))
    (hx : Reads γ (fun w => R w (x w))) :
    Reads γ (fun w => buffer (R w) ((v w).push (x w))) := by
  obtain ⟨a,h⟩ := hv
  obtain ⟨b,g⟩ := hx
  refine ⟨.apply .push a b,fun i => ?_⟩
  let u := a.eval (γ i)
  let z := b.eval (γ i)
  change buffer (R i) _ (u.push z)
  have sz : u.data.size = n i := (h i).1
  refine ⟨?_,?_,rfl⟩
  · change (u.data.push z).size = _
    rw [Array.size_push,sz]
  intro j
  by_cases lt : j.val < n i
  · rw [Vector.getElem_push_lt lt]
    have ne : j.val ≠ u.data.size := by omega
    change R i _ ((u.data.push z)[j.val]?.getD (.wire 0))
    rw [Array.getElem?_push,if_neg ne]
    exact (h i).2 ⟨_,lt⟩
  · have eq : j.val = n i := by omega
    have eq' : j.val = u.data.size := eq.trans sz.symm
    change R i _ ((u.data.push z)[j.val]?.getD (.wire 0))
    rw [Array.getElem?_push,if_pos eq',Option.getD_some]
    simp only [eq,Vector.getElem_push_eq]
    exact g i

end Reads

def Makes.save {v : ∀ w, Vector (X w) (n w)} {x : ∀ w, X w}
    (hv : Reads γ (fun w => buffer (R w) (v w))) (hx : Reads γ (fun w => R w (x w))) :
    Makes γ (fun w => Job.save (v w) (x w)) (fun w => buffer (R w)) := by
  obtain ⟨t,h⟩ := hv.push hx
  refine ⟨.bind .visit (.ret (.compose t (.apply .fst .arg .arg))),fun w => ?_⟩
  exact .advance fun _ => .ret (h w)

structure Fill (A : Type) (n k : ℕ) where
  i : ℕ
  data : Vector A i
  size : i+k = n

def Fill.run {n k : ℕ} (f : Fin n → Job A) (v : Fill A n k) :=
  Job.forwardBuild f k v.data v.size

def Fill.image {n k : ℕ} (R : Image A) : Image (Fill A n k) := fun v => buffer R v.data

def Makes.build {f : ∀ i, Fin (n i) → Job (X i)} (hn : Num γ n)
    (h : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (i : ∀ w, Fin (n (σ w))), Num δ (fun w => (i w).val) →
        Makes δ (fun w => f (σ w) (i w)) (fun w => R (σ w))) :
    Makes γ (fun w => Job.build (f w) (n w) le_rfl) (fun w => buffer (R w)) := by
  refine Makes.loop (Y := fun w k => Fill (X w) (n w) k)
    (fun i _ => Fill.run (f i)) (fun w _ => Fill.image (R w)) hn
    (fun w => ⟨0,Vector.emptyWithCapacity _,Nat.zero_add _⟩) (Reads.empty n) ?_ ?_
  · intro D δ σ s a ha
    simp only [Fill.run,Job.forwardBuild]
    apply Makes.pure
    refine ha.weaken ?_
    rintro i d h
    change buffer (R (σ i)) (a i).data d at h
    have eq := (a i).size
    simp only [Nat.add_zero] at eq
    exact (show ∀ {n m : ℕ} (v : Vector (X (σ i)) n) (e : n=m),
        buffer (R (σ i)) v d → buffer (R (σ i)) (e ▸ v : Vector _ m) d from
        fun v e hv => by subst e; exact hv) (a i).data eq h
  · intro D δ σ s k _ a ha
    simp only [Fill.run,Job.forwardBuild]
    refine Begin.start ?_
    have buf : Reads δ (fun w => buffer (R (σ w)) (a w).data) := ha
    let i := fun w => (⟨(a w).i,by have := (a w).size; omega⟩ : Fin (n (σ w)))
    refine Part.bind (h s i buf.size) ?_
    intro Z ζ ρ t x hx
    refine Part.bind (Makes.save (buf.sub t) hx) ?_
    intro B β τ l v hv
    refine Part.resume (fun w => ⟨_,v w,by have := (a (ρ (τ w))).size; omega⟩) hv ?_
    exact fun _ => rfl

end SymbolicRank.Indexed
