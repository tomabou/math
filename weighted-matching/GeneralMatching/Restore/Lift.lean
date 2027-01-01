import GeneralMatching.Restore.Contacts

/-! 非葉の列を親から順に開けば、全体の完全マッチングが得られる。 -/
namespace GM.Restore
open Finset Search Owner WM
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {z a b i j k v w e n m : ℕ}
  {r : ℕ → ℕ} {S T : Nodes} {M N X : List ℕ} {q : Tags} {t : Atlas}
  {l : Listing} {y : ℕ → ℝ}

abbrev Box := Atlas × Indices × List ℕ

def attach (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (v : ℕ) (l : Ports) (M : List ℕ) : Box :=
  let a := owner n t v
  let X := GM.around a l
  (t,touch n b t (setPort n t h v) X,X++M)

def expand (n : ℕ) (b : Files) (q : Tags) (x : Box) (u : Named) :=
  let t := switch false n q u.1 x.1 u.2
  let v := port n x.2.1 u.1
  attach n b t x.2.1 v u.2 x.2.2

def walk (n : ℕ) (b : Files) (q : Tags) (x : Box) (l : Listing) :=
  l.foldl (expand n b q) x

def materialize (n : ℕ) (b : Files) (l : Listing) (M : List ℕ) :=
  let q := tags n l
  let t := install n l q
  let h := touch n b t .empty M
  (walk n b q (t,h,M) (l.filter GM.fork)).2.2

variable {b' : Files} {x : Box}

structure SetUp (n : ℕ) (F : Tree) (G : Network) (K : Cycles)
    (r : ℕ → ℕ) (q : Tags) (x : Box) : Prop where
  ready : Ready F G K x.2.2
  small : Peel.Short n F.I
  sizes : Tagged n F r q
  table : Stamped n F r x.1
  point : Appointed n F G x.2.2 x.2.1

theorem SetUp.expand (h : SetUp n F G K r q x) (data : Records n G b') (o : Unfold F 0 z) :
    let stage := Restore.expand n b' q x (named K z)
    SetUp n o.tree G K r q stage ∧
      (∀ N, Filled o.tree G K stage.2.2 N → Filled F G K x.2.2 N) := by
  have d := h.ready.toDesign
  have t := h.table.cut o d h.sizes (h.small.sub F.leaves_sub)
  have sm := h.small.sub o.keep.small
  have hv := h.point z o.root
  obtain ⟨ha,pin⟩ := hv.release o d
  have eq := t.owner sm ((d.restrict o.keep).leaves.symm ▸ hv.2.1 : port n x.2.1 z ∈ o.tree.leaves)
  have add := around_ok d o.branch ha
  simp only [Restore.expand,named,attach,eq]
  exact ⟨⟨h.ready.add o ha pin add,sm,h.sizes.cut o,t,
    appoint_more h.ready h.small data o t h.point rfl add⟩,
    fun _ => h.ready.restore o add.cycle⟩

theorem walk_spec (h : SetUp n F G K r q x) (data : Records n G b') (ord : Order F K l) :
    Filled F G K x.2.2 (walk n b' q x l).2.2 := by
  induction l generalizing F x with
  | nil =>
    have eq : F.branch = ∅ := by
      have e := ord.rows.length
      exact card_eq_zero.mp e.symm
    exact h.ready.base eq
  | cons u l ih =>
    obtain ⟨z,rfl,o,z'⟩ := ord.step
    exact (h.expand data o).2 _ (ih (h.expand data o).1 z')

theorem materialize_spec (h : Sound F G K y) (m : Search.Matching (board F G y) M 0)
    (sm : Peel.Short n F.I) (data : Records n G b') (x : Ordered F K l) :
    Minimum G (materialize n b' l M) := by
  have d := h.toDesign
  have c := ready h m
  obtain ⟨r,g,v⟩ := compute_tags d x sm
  have setup := install_ok d x sm g v
  exact verified h m (walk_spec (x:=(install n l (tags n l),_,M))
    ⟨c,sm,v,setup,appointed c sm data setup⟩ data (order x d))

end
end GM.Restore

