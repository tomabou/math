import GMP.Near.Virtual.Binary

/-!
# Building a virtual forest from a sorted sample tape

All owners use the same sorting pass and the same stack. The result
contains the slot table, event order, event journal and child table.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample

abbrev Config := ℕ × ℕ × ℕ × ℕ
abbrev Source := Config × Store × Tape × Tape
abbrev Data := Tape × Array ℕ × Journal × Tape

def pipeline (p : Sample.Input → Run Tape) (o : Params → Run (Array ℕ))
    (f : Input → Run State) (r : Rows → Run Tape) (x : Source) : Run Data :=
  Cost.bind (p ((x.1.1,x.1.2.1),x.2.1,x.2.2.1)) fun a =>
  Cost.bind (o ((x.1.1,x.1.2.2),x.2.1,a,x.2.2.2)) fun b =>
  Cost.bind (f (a,b)) fun y =>
  Cost.bind (r (x.2.1,a,y.2)) fun c =>
  ret (a,b,y.2,c)

def build := pipeline Sample.allocate order scan scatter

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedPipeline {p : Sample.Input → Run Tape} {o : Params → Run (Array ℕ)}
    {f : Input → Run State} {r : Rows → Run Tape}
    (hp : Checked F (fun x => keep x (p x))) (ho : Checked F (fun x => keep x (o x)))
    (hf : Checked F (fun x => keep x (f x))) (hr : Checked F (fun x => keep x (r x))) :
    Checked F (fun x => keep x (pipeline p o f r x)) := by
  have first : Move F (fun x : Source =>
      ((x.1,x.2.2.2),(x.1.1,x.1.2.1),x.2.1,x.2.2.1)) := by certify_cost
  have sort : Move F (fun x : (Config × Tape) × Sample.Input × Tape =>
      ((x.1.1,x.2.1.2.2),(x.1.1.1,x.1.1.2.2),x.2.1.2.1,x.2.2,x.1.2)) := by certify_cost
  have pass : Move F (fun x : (Config × Tape) × Params × Array ℕ =>
      ((x.1.1,x.1.2,x.2.1.2.1,x.2.1.2.2.2),x.2.1.2.2.1,x.2.2)) := by certify_cost
  have place : Move F (fun x : (Config × Tape × Store × Tape) × Input × State =>
      ((x.1.1,x.1.2.1,x.1.2.2.2,x.2.1.2),x.1.2.2.1,x.2.1.1,x.2.2.2)) := by certify_cost
  have done : Move F (fun x : (Config × Tape × Tape × Array ℕ) × Rows × Tape =>
      ((x.1.1,x.2.1.1,x.1.2.1,x.1.2.2.1),x.2.1.2.1,x.1.2.2.2,x.2.1.2.2,x.2.2)) := by
    certify_cost
  exact .pipe (.input first (.frame hp)) (.pipe (.input sort (.frame ho))
    (.pipe (.input pass (.frame hf)) (.pipe (.input place (.frame hr)) (.value done))))

theorem checkedBuild : Checked F (fun x => keep x (build x)) :=
  checkedPipeline checkedAllocate checkedOrder checkedScan checkedScatter

end Syntax

structure Built (s : Store) (t q : Tape) (R N K H G : ℕ) (y : Data) : Prop where
  book : Ledger s t R N K H G y.1
  trace : Transcript s y.1 q R N K H y.2.1 y.2.2.1
  binary : Binary s y.1 R N K H y.2.2.1 y.2.2.2

variable {s : Store} {t q : Tape} {R N K H G : ℕ}

private theorem budget {A E d e f g : ℕ}
    (eq : A = slots R t.size G+1) (len : E = 2*A+q.size)
    (p : d ≤ 85+68*slots R t.size G)
    (o : e ≤ 82+44*radix R K H+311*E)
    (i : f ≤ 5+27*E) (r : g ≤ 5+30*A) (pos : 0 < G) :
    d+(e+(f+(g+0+1)+1)+1)+1 ≤
      2700*(R+K+H+t.size/G+q.size+1) := by
  have := Sample.count_le t.size pos
  have nonneg : 0 ≤ t.size/G := Nat.zero_le _
  unfold radix at o
  unfold slots at eq p
  omega

theorem pipeline_spec {p : Sample.Input → Run Tape} {o : Params → Run (Array ℕ)}
    {f : Input → Run State} {r : Rows → Run Tape}
    (tree : Physical s N K H) (tok : Ordered R N t) (fit : Sample.Fits R K q) (pos : 0 < G)
    (hp : let v := p ((R,G),s,t)
      Stored s t R G v.1 ∧ v.2 ≤ 85+68*slots R t.size G)
    (ho : ∀ a, Registry s R N K H a →
      let v := o ((R,K,H),s,a,q)
      Schedule s a q R H v.1 ∧ v.2 ≤ 82+44*radix R K H+311*events a q)
    (hf : ∀ a b, Sweep s a q R N K H b →
      let v := f (a,b)
      Transcript s a q R N K H b v.1.2 ∧ v.2 ≤ 5+27*events a q)
    (hr : ∀ a z, Forest s a R N K H z →
      let v := r (s,a,z)
      Binary s a R N K H z v.1 ∧ v.2 ≤ 5+30*a.size) :
    let v := pipeline p o f r ((R,G,K,H),s,t,q)
    Built s t q R N K H G v.1 ∧ v.2 ≤ 2700*(R+K+H+t.size/G+q.size+1) := by
  obtain ⟨stored,cp⟩ := hp
  have book : Ledger s t R N K H G (p ((R,G),s,t)).1 := ⟨tree,tok,pos,stored⟩
  obtain ⟨sorted,co⟩ := ho _ book.registry
  obtain ⟨trace,cf⟩ := hf _ _ ⟨book.registry,fit,sorted⟩
  obtain ⟨bin,cr⟩ := hr _ _ (forest book trace.linked)
  exact ⟨⟨book,trace,bin⟩,budget stored.size rfl cp co cf cr pos⟩

theorem build_spec (tree : Physical s N K H) (tok : Ordered R N t) (fit : Sample.Fits R K q)
    (pos : 0 < G) :
    let v := build ((R,G,K,H),s,t,q)
    Built s t q R N K H G v.1 ∧ v.2 ≤ 2700*(R+K+H+t.size/G+q.size+1) :=
  pipeline_spec (p := Sample.allocate) (o := order) (f := scan) (r := scatter)
    tree tok fit pos (allocate_spec R G s t) (fun _ h => order_spec h fit)
    (fun _ _ h => scan_spec h) (fun _ _ h => scatter_spec h)

end GMP.Near.Virtual
