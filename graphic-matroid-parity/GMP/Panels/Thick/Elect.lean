import GMP.Panels.Thick.Calendar
import GMP.Local.ReadName
import GMP.Panels.Decoder.Run

/-!
# Finding an original reader of a projected coordinate

A vote travels from an original label with nonzero cofactor to its
first ancestor of the target height. Among the deepest such votes,
a highest-level label lies in the reader band.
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


/-! On each selected original position locate the first occupied
ancestor that attains the prescribed target. The search is local to
the supplied group. -/

theorem active_cover (hj : h.family.keep k j) (xq : x ∈ h.original Q)
    (inside : x ∈ h.members j) : h.used Q j := by
  obtain ⟨p,mem,b,rfl⟩ := h.original_iff.mp xq
  exact h.used_iff.mpr ⟨p,mem_inter.mpr ⟨mem,(h.endpoint hj.1 _ _).mpr inside⟩⟩

structure Plateau (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (x : Node n m) (j : ℕ) : Prop where
  valid : h.family.keep k j
  within : h.members j ⊆ h.members i
  point : x ∈ h.members j
  equal : h.target j Q = h.target i Q
  strict : ∀ v, h.family.keep k v → x ∈ h.members v → h.members v ⊂ h.members j →
    h.target v Q < h.target i Q

theorem plateau_at (wit : h.Witness i Q) (xq : x ∈ h.original Q)
    (xi : x ∈ h.members i) : ∃ j, Plateau h i Q x j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ok : ∃ j, h.family.keep k j ∧ x ∈ h.members j ∧ h.members j ⊂ h.members i ∧
        h.target i Q ≤ h.target j Q
    · obtain ⟨j,hj,xj,sub,ge⟩ := ok
      obtain ⟨p,mp,v⟩ := h.child_of wit.keep hj sub
      obtain ⟨hp,t,_⟩ := h.mem_children.mp mp
      have w := wit.descend hp t.1
      have x₀ := v xj
      have eq := le_antisymm (wit.target_mono hp t.1 (active_cover hp xq x₀))
        (ge.trans (w.target_mono hj v (active_cover hj xq xj)))
      obtain ⟨j,b⟩ := ih p (h.before wit.keep mp) w x₀
      exact ⟨j,b.valid,b.within.trans t.1,b.point,b.equal.trans eq,
        fun _ hi a s => (b.strict _ hi a s).trans_eq eq⟩
    exact ⟨i,wit.keep,Subset.rfl,xi,rfl,fun j hj xj sub =>
      lt_of_not_ge (fun ge => ok ⟨j,hj,xj,sub,ge⟩)⟩

structure Gate (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (test : ℕ → Bool) : Prop where
  zero : test 0 = true
  above : ∀ j, h.family.keep k j → h.members i ⊆ h.members j → test (h.CutId j) = true
  below : ∀ j, h.family.keep k j → h.members j ⊂ h.members i →
    (test (h.CutId j) = true ↔ h.target i Q ≤ h.target j Q)

theorem Plateau.aim (e : Plateau h i Q x j) (wit : h.Witness i Q)
    (xq : x ∈ h.original Q) (plan : Gate h i Q test) : Aim h j x test := by
  refine ⟨e.valid,e.point,?_,?_,plan.zero⟩
  · intro d hd jd
    rcases h.laminar _ (h.pos wit.keep) _ (h.pos hd) _ (e.within e.point) (jd e.point) with l|r
    · exact plan.above d hd l
    by_cases l : h.members i ⊆ h.members d
    · exact plan.above d hd l
    exact (plan.below d hd ⟨r,l⟩).mpr
      (e.equal.ge.trans ((wit.descend hd r).target_mono e.valid jd (active_cover e.valid xq e.point)))
  intro d hd xd s hit
  exact (e.strict d hd xd s).not_ge
    ((plan.below d hd ⟨s.1.trans e.within,fun rev => s.2 (e.within.trans rev)⟩).mp hit)

theorem Plateau.holds (e : Plateau h i Q x j) (hi : h.family.keep k i)
    (vis : (h.visible i Q).coeff y ≠ 0) (xq : x ∈ h.original Q)
    (s : h.Seat i Q d) : h.members d ⊆ h.members j :=
  s.contains hi vis e.valid e.within
    (h.child_forced (h.witness hi (h.visible_iff.mp vis).1) e.valid e.within vis
      (active_cover e.valid xq e.point) e.equal)

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


abbrev Vote := ℕ × ℕ × ℕ

def Beats (a b : Vote) : Prop :=
  b.1 = 0 ∨ b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2.1 ≤ a.2.1)

def prefer (a b : Vote) : Bool :=
  if b.1 = 0 then true
  else if b.1 < a.1 then true else if a.1 = b.1 then decide (b.2.1 ≤ a.2.1) else false

theorem prefer_iff (a b : Vote) : prefer a b = true ↔ Beats a b := by
  simp only [prefer,Beats]
  split_ifs <;> simp_all
  omega

theorem Beats.refl (a : Vote) : Beats a a := .inr (.inr ⟨rfl,le_rfl⟩)

theorem Beats.trans {a b c : Vote} (p : Beats a b) (q : Beats b c) : Beats a c := by
  unfold Beats at *
  omega

theorem converse {a b : Vote} (p : prefer a b ≠ true) : Beats b a := by
  rw [Ne,prefer_iff] at p
  unfold Beats at *
  omega

def better (a b : Vote) := if prefer a b then a else b

def voters (f : ℕ → Vote) (m : ℕ) :=
  Micro.sweep (fun i a => better (f i) a) (0,0,0) m

theorem best (f : ℕ → Vote) (m : ℕ) :
    (∀ i < m, Beats (voters f m) (f i)) ∧
      ((voters f m).1 = 0 ∨ ∃ i < m, voters f m = f i) := by
  induction m with
  | zero => exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim,.inl rfl⟩
  | succ m ih =>
    have eq : voters f (m+1) = if prefer (f m) (voters f m) then f m else voters f m := rfl
    rw [eq]
    split
    next hit =>
      refine ⟨?_,.inr ⟨m,by omega,rfl⟩⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · exact ((prefer_iff _ _).mp hit).trans (ih.1 i l)
      exact Beats.refl _
    next miss =>
      constructor
      · intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
        · exact ih.1 i l
        exact converse miss
      rcases ih.2 with a|⟨i,li,e⟩
      · exact .inl a
      exact .inr ⟨i,by omega,e⟩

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


theorem beta_real (hi : h.family.keep k i) (one : h.beta i Q x = 1) :
    x ∈ h.original Q ∧ x ∈ h.members i := by
  obtain ⟨p,m,b,rfl⟩ := h.original_iff.mp (h.beta_within hi Q _ (one.trans_ne one_ne_zero))
  exact ⟨h.original_iff.mpr ⟨p,(mem_inter.mp m).1,b,rfl⟩,
    (h.endpoint hi.1 p b).mp (mem_inter.mp m).2⟩

theorem Plateau.seat (e : Plateau h i Q x j) (hi : h.family.keep k i)
    (vis : (h.visible i Q).coeff y ≠ 0) (xq : x ∈ h.original Q)
    (s : h.Seat i Q d) (xd : x ∈ h.members d) : j = d := by
  have dj := e.holds hi vis xq s
  refine h.frame.date.distinct e.valid.1 s.keep.1 (Subset.antisymm ?_ dj)
  exact by_contra fun no => s.same.not_lt (e.strict d s.keep xd ⟨dj,no⟩)

def poll (src : Trail.Source) (H : ℕ) (t : Sparse) (test : ℕ → Bool) (x : ℕ) : Vote :=
  let u := (find src.2.2 H t test x).1
  ((Ancestry.cut src.2.2 u).start + 1,age src x,x)

variable {cnt : ℕ} {g₀ : ℕ → Vote}

structure Election (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (cnt : ℕ) (g₀ : ℕ → Vote) : Prop where
  present : ∀ y, h.beta i Q y = 1 → ∃ p < cnt, ∃ j, Plateau h i Q y j ∧
    g₀ p = ((boundary h j).start+1,h.level y,num y)
  sound : ∀ p < cnt, (g₀ p).1 ≠ 0 → ∃ y, h.beta i Q y = 1 ∧
    ∃ j, Plateau h i Q y j ∧ g₀ p = ((boundary h j).start+1,h.level y,num y)

theorem winner (e : Election h i Q cnt g₀) (lit : h.Illuminated Q)
    (hi : h.family.keep k i) (active : h.used Q i) :
    ∃ x, h.Readable i Q x ∧ (voters g₀ cnt).2.2 = num x := by
  obtain ⟨u,s⟩ := h.find_seat hi active
  obtain ⟨x,vis⟩ := lit.exits i hi active
  obtain ⟨y,band,yes⟩ := h.read_exists lit hi active s
  obtain ⟨p,lp,d,b,pv⟩ := e.present y yes
  obtain rfl := b.seat hi vis (beta_real hi yes).1 s band.1
  have w := (best g₀ cnt).1 p lp
  rw [pv] at w
  have nz : (voters g₀ cnt).1 ≠ 0 := by
    simp only [Beats] at w
    omega
  obtain ⟨q,lq,eq⟩ := (best g₀ cnt).2.resolve_left nz
  rw [eq] at w nz
  obtain ⟨z,one,j,zp,v⟩ := e.sound q lq nz
  have sub := zp.holds hi vis (beta_real hi one).1 s
  have low : (boundary h j).start ≤ _ := ((h.contains_wall zp.valid s.keep).mpr sub).1
  change _ ≤ (boundary h d).start at low
  rw [v] at w
  simp only [Beats] at w
  have same : (boundary h j).start = (boundary h d).start := by omega
  have jm := h.charts_ready.start_inj (h.cut_lt zp.valid) (h.cut_lt s.keep) same
  obtain rfl := h.frame.date.cid_inj zp.valid s.keep jm
  have ge : h.level y ≤ h.level z := by omega
  have area : h.ReaderBand j Q z := by
    refine ⟨zp.point,?_⟩
    rcases band.2 with a|a
    · exact .inl (a.trans ge)
    exact .inr (a.trans (Nat.add_le_add_left ge _))
  exact ⟨z,h.from_band s area one,by rw [eq,v]⟩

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


open Decoder

variable {X : Array ℕ} {Y : Array Bit} {E₁ : Schedule X.size Q}

def vertex (X : Array ℕ) (p : ℕ) := 2*(X[p/2]?.getD 0)+(p%2)+1

theorem vertex_eq (read : Encodes X (Fin.val ∘ E₁.id))
    (n : ℕ) (p : Fin (2*X.size)) : vertex X p.val = num (E₁.node n p) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := number_bijective.2 p
  have got : X[j.val]? = some (E₁.id j).val := read.2 j
  rw [Schedule.node,E₁.edge_at]
  change 2*(X[(2*j.val+b.toNat)/2]?.getD 0)+((2*j.val+b.toNat)%2)+1 =
    2*(E₁.id j).val + b.toNat + 1
  have bound : b.toNat < 2 := by cases b <;> decide
  rw [show (2*j.val+b.toNat)/2=j.val by omega,got,
    show (2*j.val+b.toNat)%2 = b.toNat by omega]
  rfl

theorem bit_eq {E₁ : Schedule X.size (Q ∩ h.pairs i)}
    (read : Encodes X (Fin.val ∘ E₁.id)) (beta : Beta h i Q X Y) (p : Fin (2*X.size)) :
    Y[p.val]?.getD 0 = h.beta i Q (E₁.node n p) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := number_bijective.2 p
  have got : X[j.val]? = some (E₁.id j).val := read.2 j
  rw [Schedule.node,E₁.edge_at]
  exact congrArg (fun z => Option.getD z 0) (beta.2 j _ got b)

def castVote (src : Trail.Source) (H : ℕ) (t : Sparse) (test : ℕ → Bool)
    (X : Array ℕ) (Y : Array Bit) (p : ℕ) :=
  if Y[p]?.getD 0 = 1 then poll src H t test (vertex X p) else (0,0,0)

theorem castVote_eq {E₁ : Schedule X.size (Q ∩ h.pairs i)} (hi : h.family.keep k i)
    (wit : h.Witness i Q) (read : Encodes X (Fin.val ∘ E₁.id)) (beta : Beta h i Q X Y)
    (jump : Jumps h H table) (gate : Gate h i Q test)
    (p : Fin (2*X.size)) (one : h.beta i Q (E₁.node n p) = 1) :
    ∃ d, Plateau h i Q (E₁.node n p) d ∧
      castVote (Trail.source h) H table test X Y p.val =
        ((boundary h d).start+1,h.level (E₁.node n p),num (E₁.node n p)) := by
  obtain ⟨orig,mem⟩ := beta_real hi one
  obtain ⟨d,here⟩ := plateau_at wit orig mem
  have eq := ((here.aim wit orig gate).spec jump.standard jump.cover).1
  refine ⟨d,here,?_⟩
  simp only [castVote,bit_eq read beta,one,ite_true,poll,vertex_eq read n p,
    show (Trail.source h).2.2 = h.charts from rfl,eq,age_at,boundary]

theorem election (hi : h.family.keep k i)
    (wit : h.Witness i Q) (recX : Recorded (Q ∩ h.pairs i) X) (beta : Beta h i Q X Y)
    (jump : Jumps h H table) (gate : Gate h i Q test) :
    Election h i Q (2*X.size) (castVote (Trail.source h) H table test X Y) := by
  obtain ⟨E₁,read⟩ := recX.schedule
  constructor
  · intro y yes
    obtain ⟨p,rfl⟩ := (E₁.covers h _).mp (h.beta_within hi Q _ (yes.trans_ne one_ne_zero))
    exact ⟨p.val,p.isLt,castVote_eq hi wit read beta jump gate p yes⟩
  intro p lp hit
  have one : h.beta i Q (E₁.node n ⟨p,lp⟩) = 1 := by
    rw [← bit_eq read beta]
    by_contra no
    rw [castVote,ite_eq_right no] at hit
    exact hit rfl
  exact ⟨_,one,castVote_eq hi wit read beta jump gate _ one⟩

end GMP.Panels.Thick.Navigation
