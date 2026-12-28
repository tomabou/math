import GMP.Panels.Thick.Navigate
import GMP.Local.Focus
import GMP.Panels.Thick.Scatter

/-!
# Recovering the day of each cut needed by a two-coordinate correction

The auxiliary pair splitting a cut can also split its parent. When it
does, a strictly smaller occupied height implies the existence of
another selected pair outside the child. This gives an immediate
witness to the day, either through an input pair or through a different
child. In all cases a single pass through the pairs suffices.
-/

namespace GMP.Panels.Thick.Navigation

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

def records (n m : ℕ) := m+(2*m+n+1)
abbrev Twin := ℕ × ℕ × ℕ

def twin (n m p : ℕ) : Twin :=
  if p < m then (2*p+1,2*p+2,1) else (2*p+n+1,2*p+n+2,0)

inductive Names : Twin → Node n m → Node n m → Prop
  | input (p : Fin m) :
    Names (twin n m p.val) (.inl (p,false)) (.inl (p,true))
  | extra (p : Fin (2*m+n+1)) :
    Names (twin n m (m+p.val)) (.inr (.inr (p,false))) (.inr (.inr (p,true)))

theorem names_exist (lt : d < records n m) :
    ∃ x y : Node n m, Names (twin n m d) x y := by
  by_cases l : d < m
  · exact ⟨_,_,.input ⟨d,l⟩⟩
  let p : Fin (2*m+n+1) := ⟨d-m,by unfold records at lt; omega⟩
  have e : d = m+p.val := by dsimp [p]; omega
  rw [e]
  exact ⟨_,_,.extra p⟩

variable {v : Twin}

theorem Names.numbers (pair : Names v x y) : v.1 = num x ∧ v.2.1 = num y := by
  cases pair with
  | input p => simp [twin,p.isLt,num,Tree.inputId]
  | extra p => simp [twin,num,aux]; omega

theorem direct_swap (direct : h.direct i x y) : h.direct i y x :=
  ⟨direct.2.1,direct.1,fun u a b c => direct.2.2 u a c b⟩

theorem extra_dummy {p : Fin (2*m+n+1)} (hi : h.family.keep k i)
    (mem : Sum.inr (.inr (p,false)) ∈ h.members i) :
    ((.inr (.inr (p,false)),.inr (.inr (p,true))) ∈ t.dummy) ∨
    ((.inr (.inr (p,true)),.inr (.inr (p,false))) ∈ t.dummy) := by
  rcases h.census hi.1 mem with ⟨p,_,e⟩|⟨e,me,side⟩
  · contradiction
  obtain ⟨v,b,rfl⟩ := h.dummy me
  cases b <;> simp at side <;> subst v
  · exact .inl me
  exact .inr me

theorem Names.dated (pair : Names v x y) (hi : h.family.keep k i)
    (direct : h.direct i x y) :
    h.level x + h.level y - v.2.2 = h.day i := by
  cases pair with
  | input p =>
    have price := h.direct_level hi direct
    have e : h.prices.slack (.inl (p,false),.inl (p,true)) = 1 :=
      (h.admissible (empty_subset _) {p}).real_levels _ (mem_image.mpr ⟨p,mem_singleton_self _,rfl⟩)
    rw [e] at price
    rw [twin,ite_eq_left p.isLt]
    dsimp only
    omega
  | extra p =>
    rw [twin,ite_eq_right (show ¬ m+p.val < m by omega)]
    dsimp only
    rcases extra_dummy hi direct.1 with e|e
    · have price := h.direct_level hi direct
      rw [(h.admissible (empty_subset _) ∅).dummy_levels _ e] at price
      omega
    have price := h.direct_level hi (direct_swap direct)
    rw [(h.admissible (empty_subset _) ∅).dummy_levels _ e] at price
    omega

def HasDay (h : FrozenChart G s t k a) (i : ℕ) :=
  ∃ d < records n m, ∃ x y, Names (twin n m d) x y ∧ h.direct i x y

theorem from_direct {p : Fin m} (hi : h.family.keep k i)
    (a : h.exposedHere i (.inl (p,b))) : HasDay h i := by
  have line := (h.endpoint hi.1 p b).mpr a.1
  refine ⟨p.val,by unfold records; omega,_,_,.input p,(h.endpoint hi.1 p false).mp line,
    (h.endpoint hi.1 p true).mp line,?_⟩
  intro j mj l _
  have hj := (h.mem_children.mp mj).1.1
  exact a.2 j mj ((h.endpoint hj p b).mp ((h.endpoint hj p false).mpr l))

theorem from_dummy {e : Node n m × Node n m} (me : e ∈ t.dummy)
    (a : h.direct i e.1 e.2) : HasDay h i := by
  obtain ⟨p,b,rfl⟩ := h.dummy me
  refine ⟨m+p.val,by unfold records; omega,_,_,.extra p,?_⟩
  cases b
  · exact a
  exact direct_swap a
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem from_branch (mj : j ∈ h.children i) (inward : h.bud j ∈ h.members i) :
    HasDay h i := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  obtain ⟨me,a,b⟩ := h.split hj.1
  apply from_dummy me
  refine ⟨sub.1 a,inward,?_⟩
  intro u mu hu
  obtain rfl : u = j := by
    by_contra ne
    exact disjoint_left.mp (h.child_disjoint mu mj ne) hu a
  exact b

theorem split_single (hi : h.family.keep k i) (mj : j ∈ h.children i) (off : ¬ HasDay h i) :
    (h.tip j,h.bud j) = (h.tip i,h.bud i) := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  obtain ⟨me,here,_⟩ := h.split hj.1
  by_contra ne
  exact off (from_branch mj ((h.paired hi.1 me ne).mp (sub.1 here)))

theorem day_required (hi : h.family.keep k i)
    (mj : j ∈ h.children i) (low : h.target j Q < h.target i Q) : HasDay h i := by
  by_contra off
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  have eq := split_single hi mj off
  have same : h.base i = h.base j :=
    congrArg h.level (congrArg Prod.fst eq).symm
  have incl : h.pairs i ⊆ h.pairs j := by
    intro p mem
    have m := (h.endpoint hi.1 p false).mp mem
    by_cases a : h.exposedHere i (.inl (p,false))
    · exact (off (from_direct hi a)).elim
    have yes : ∃ l ∈ h.children i, Sum.inl (p,false) ∈ h.members l := by
      by_contra no
      exact a ⟨m,fun l ml q => no ⟨l,ml,q⟩⟩
    obtain ⟨l,ml,here⟩ := yes
    have e := (split_single hi ml off).trans eq.symm
    have tip : h.tip l ∈ h.members j := by rw [show h.tip l = h.tip j from congrArg Prod.fst e]; exact (h.split hj.1).2.1
    obtain rfl : l = j := by
      by_contra ne
      exact disjoint_left.mp (h.child_disjoint ml mj ne) (h.split (h.mem_children.mp ml).1.1).2.1 tip
    exact (h.endpoint hj.1 p false).mpr here
  rw [FrozenChart.target,FrozenChart.target,same,Subset.antisymm incl (h.pair_subset sub.1)] at low
  exact Nat.lt_irrefl _ low

theorem direct_day (hi : h.family.keep k i) (raw : x ∈ h.directSlots i Q d) :
    HasDay h i := by
  obtain ⟨real,a,_⟩ := mem_filter.mp raw
  obtain ⟨p,_,b,rfl⟩ := h.original_iff.mp real
  exact from_direct hi a
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

def age (z : Trail.Source) (x : ℕ) := (Trail.packet (z,x)).2.2.2.1

def issue (z : Trail.Source) (H : ℕ) (table : Sparse) (a : Twin) : Pair :=
  let c := z.2.2
  let j := (junction c H table a.1 a.2.1).1
  if contains c a.1 j && contains c a.2.1 j then
    (j,age z a.1 + age z a.2.1 - a.2.2) else (0,0)

def dates (n m : ℕ) (z : Trail.Source) (H : ℕ) (table : Sparse) :=
  batch z.2.2.1.size (fun i => issue z H table (twin n m i)) (records n m)

@[simp] theorem age_at (h : FrozenChart G s t k a) (x : Node n m) :
    age (Trail.source h) (num x) = h.level x := by rw [age,Trail.packet_at]

theorem Jumps.issued (st : Jumps h H table) (hi : h.family.keep k i) {v : Twin}
    (src : Names v x y) (direct : h.direct i x y) :
    issue (Trail.source h) H table v = (h.CutId i,h.day i) := by
  have eq := (st.meet (show h.Junction i x y i from ⟨hi,Subset.rfl,direct⟩)).1
  have yes := (contains_iff hi x).mpr direct.1
  have other := (contains_iff hi y).mpr direct.2.1
  obtain ⟨l,r⟩ := src.numbers
  simp only [issue,l,r,show (Trail.source h).2.2 = h.charts from rfl,eq,yes,other,
    Bool.and_self,ite_true,age_at,src.dated hi direct]

theorem Jumps.agree (st : Jumps h H table) (hi : h.family.keep k i) {v : Twin}
    (src : Names v x y) (hit : (issue (Trail.source h) H table v).1 = h.CutId i) :
    (issue (Trail.source h) H table v).2 = h.day i := by
  obtain ⟨l,r⟩ := src.numbers
  simp only [issue,l,r,show (Trail.source h).2.2 = h.charts from rfl] at hit
  split at hit
  next both =>
    dsimp only at hit
    rw [hit] at both
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp both
    obtain ⟨j,meet,eq,_⟩ := st.junction_exists hi ((contains_iff hi _).mp a) ((contains_iff hi _).mp b)
    obtain rfl := h.frame.date.cid_inj hi meet.keep (hit.symm.trans eq)
    rw [st.issued hi src meet.meet]
  exact ((cid_pos h.family k i).ne hit).elim

def Dated (h : FrozenChart G s t k a) (d : Sparse) :=
  ∀ {i}, h.family.keep k i → HasDay h i → d.value (h.CutId i) = h.day i

theorem Jumps.dates_ok (st : Jumps h H table) :
    Dated h (dates n m (Trail.source h) H table) := by
  rintro i hi ⟨p,lt,x,y,src,direct⟩
  have room : h.CutId i < (Trail.source h).2.2.1.size := by
    change h.CutId i < h.charts.1.size
    rw [h.table_size]; exact h.cut_lt hi
  unfold dates
  refine batch_eq room ?_ ⟨p,lt,congrArg Prod.fst (st.issued hi src direct)⟩
  intro q hq
  obtain ⟨x',y',source⟩ := names_exist hq
  exact st.agree hi source
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

variable {N M : X → ℕ} {src : X → GMP.Trail.Source} {p : X → Twin}

def prepareDay (z : (GMP.Trail.Source × Twin) × ℕ) :=
  let c := z.1.1.2.2
  let a := z.1.2
  let j := z.2
  if contains c a.1 j && contains c a.2.1 j then
    (j,age z.1.1 a.1 + age z.1.1 a.2.1 - a.2.2) else (0,0)

def prepareFormula : Formula Bit prepareDay := by
  unfold prepareDay age
  fixed_formula [containsFormula,GMP.Trail.packet_code]

def dayCode (source : View Bit src) (data : View Bit T)
    (height : Code w H) (small : Poly w H) (arg : Code w p) :
    Code w (fun z => issue (src z) (H z) (T z) (p z)) := by
  let v := junctionCode (.snd (.snd source)) data height small
    (arg.map (g := Prod.fst) (by fixed_formula))
    (arg.map (g := fun t : Twin => t.2.1) (by fixed_formula))
  let both := arg.both v
  let proj : View Bit (fun z : X × Twin × ℕ × ℕ => ((src z.1,z.2.1),z.2.2.1)) :=
    .pair (.pair (.comp (.fst .arg) source) (.fst (.snd .arg))) (.fst (.snd (.snd .arg)))
  exact both.after (Formula.focus proj prepareFormula)

def dateCode (source : View Bit src) (data : View Bit T)
    (height : Code w H) (small : Poly w H) (n : Code w N) (m : Code w M) :
    Linear w (fun x => records (N x) (M x))
      (fun x => dates (N x) (M x) (src x) (H x) (T x)) := by
  let inputs := n.both m
  let count := inputs.map (g := fun z => records z.1 z.2) (by unfold records; fixed_formula)
  let cap := Code.fixed w (Formula.length (.fst (.snd (.snd source))))
  let row := (inputs.left ℕ).after
    (g := fun z : (X × ℕ) × ℕ × ℕ => twin z.2.1 z.2.2 z.1.2) (by unfold twin; fixed_formula)
  exact batchCode cap count
    (row := fun x i => issue (src x) (H x) (T x) (twin (N x) (M x) i))
    (dayCode (.comp (.fst .arg) source) (.comp (.fst .arg) data) (height.left ℕ)
      (small.change Prod.fst (fun _ => le_rfl)) row)
end GMP.Panels.Thick.Navigation
