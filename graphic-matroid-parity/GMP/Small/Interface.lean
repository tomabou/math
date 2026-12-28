import GMP.Small.Outputs
import GMP.Small.Solve

/-!
# Small graph interface for the sparse cofactor solver

Call `setup` once, then `potential` or `flow` repeatedly, in either order.
The resulting forest and all caller-owned data survive each call.
The bound counts operations on the actual arrays, including allocation,
gates, tape reads, parent and weight accesses, and every output cell.
-/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

def publish (x : Scan) : Run (Edges × Store) :=
  Cost.bind (newArray (Y := ℕ) ()) fun colors =>
  Cost.bind (frame printAll ((x.1,x.2.2.1),(x.1.1,x.2.1.1),colors,x.2.2.2)) fun z =>
  ret (z.1.1.2,(z.1.2,z.2.2.1),z.1.1.1,z.2.2.2)

def setup (q : ℕ × Edges) : Run (Edges × Store) := Cost.bind (build q) publish

theorem publish_checked : Checked Bit publish := by
  have su : Scalar Bit Unit := .unit
  change Checked Bit publish
  certify_cost [print_checked,Checked.newArray (F := Bit) (.scalar .index)]

theorem setup_checked : Checked Bit setup := .pipe build_checked publish_checked

variable {n e : ℕ} {g : Graph n e} {q : Buffers} {c : Color n}
  {S : Finset (Fin e)} {a : Edges} {u : Printed}

def Ready.forest (r : Ready g e q c S) : Forest g :=
  ⟨S,c,fun i => r.closed i i.isLt,r.valid.fixed,r.connects⟩

theorem Ready.rep (r : Ready g e q c S) (k : Sent g q c S n u) :
    Rep r.forest ((q.2.1,u.2.1),(n,e),u.2.2) := by
  refine ⟨r.mask_size,fun i => r.mask i i.isLt,k.colors_size,fun v => k.colors v v.isLt,
    rfl,?_,k.fits,?_⟩
  · have len := k.len
    have len' := r.len
    dsimp only
    ring_nf at len len' ⊢
    omega
  intro z
  obtain ⟨p,_,pin,ok,out⟩ := k.all z
  have eq : outputs u.2.2 z = p := by
    funext i
    rw [out,ite_eq_left i.isLt]
  change Potential r.forest z (outputs u.2.2 z)
  rw [eq]
  exact ⟨ok,pin⟩

theorem publish_spec (r : Ready g e q c S) (a : Edges) :
    let z := publish (((n,e),a),q)
    z.1.1 = a ∧ Rep r.forest z.1.2 ∧ z.2 ≤ 6+n*(20*Time.width n+12) := by
  obtain ⟨k,lim⟩ := r.print
  simp only [publish,Cost.bind,frame,newArray,ret]
  simp only [initial] at k lim
  exact ⟨trivial,r.rep k,by omega⟩

theorem setup_spec (h : EdgesOf g a) :
    let z := setup (n,a)
    z.1.1 = a ∧ (∃ F : Forest g, Rep F z.1.2) ∧ z.2 ≤ price n e := by
  obtain ⟨head,⟨c,S,r⟩,lim⟩ := build_spec h
  obtain ⟨back,ok,bound⟩ := publish_spec r a
  have eq : (build (n,a)).1 = (((n,e),a),(build (n,a)).1.2) := by rw [←head]
  simp only [setup,Cost.bind]
  rw [eq]
  refine ⟨back,⟨_,ok⟩,?_⟩
  unfold price
  ring_nf at lim bound ⊢
  omega

end GMP.Small
