import GMP.Time.Search.Paint

/-!
# Integrating a roll and its one extra seed into the register

Each initially inserted source receives its own name. In every later
batch the first endpoint has a known nonzero source. The only write
outside the roll installs the new or inherited pending entrance.
-/

namespace GMP.Search.Tags

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Change

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {p : Table} {c : Config (Node n m)} {r : Roll.Data}

theorem new_gate (ok : valid A s t) (a : Action A s t k x y w d xs live)
    (l : Lump t w d xs b) (hz : z ∈ xs) :
    let c := config A s
    data c w z = assign (origin t x) (c.height w) live z := by
  intro c
  have source := (origin_pos ok.2.2.1 a.selected).ne'
  have known := ((a.known ok l).2 z).mpr (.inr (.inr hz))
  obtain ⟨seen,notYet⟩ := ((a.roster ok).exactNew z).mp hz
  have active : w.Listed z ↔ live z = true := by
    have no : ¬ t.Listed z := fun h => Bool.noConfusion (notYet.symm.trans (listed_label ok h))
    simp [a.listed ok,no,hz]
  have e : origin w z = origin t x := by rw [origin,origin,a.enters ok hz]
  simp [data,seen,e,known,active,assign,source,Entry.member]

theorem old_gate (ok : valid A s t) (a : Action A s t k x y w d xs live)
    (l : Lump t w d xs b) (hz : z ≠ b) (away : z ∉ xs) :
    data (config A s) w z = data (config A s) t z := by
  obtain ⟨known,lab,listed⟩ := a.outside ok l hz away
  cases e : t.labeled z
  · simp [data,known,lab,e]
  obtain ⟨h,lev⟩ := a.prior ok e
  simp [data,known,lab,listed,origin,h,lev,e]

def promote (u : (Change.Plan × Roll.Data) × Table) : Run (Roll.Data × Table) :=
  Cost.bind (Cost.read u.2 u.1.1.x (Entry.idle false)) fun old =>
  Cost.bind (seed u.1.1) fun b =>
  Cost.bind (Cost.edit ((u.1.2,old.source),u.2) b (Entry.idle true)) fun v =>
  Cost.bind (paint (v.1.1,v.1.2,v.2)) fun w =>
  ret (w.1,w.2.2)

theorem promote_checked : Checked Bit promote := by
  unfold promote Entry.idle
  certify_cost [seed_checked,paint_checked]

theorem promote_spec (ok : valid A s t) (h : Stores p (config A s) t)
    (a : Action A s t k x y w d xs live)
    (roll : r = Roll.encode ((config A s).height w) live xs) :
    let out := promote ((d,r),p)
    out.1.1 = r ∧ Stores out.1.2 (config A s) w ∧ out.2 ≤ 13 + 8*xs.length := by
  subst r
  let c := config A s
  obtain ⟨b,l⟩ := a.lump ok
  have src : (get p d.x).source = origin t x := by rw [a.callInfo.2.1,h.reads,data_source a.selected]
  have sz : (p.setIfInBounds (num b) (Entry.idle true)).size = Tree.capacity n m := by simp [h.size]
  obtain ⟨keep,_,size,cost,reads⟩ :=
    paint_spec (lev := c.height w) (live := live) (xs := xs) (origin t x) sz
  unfold get at src
  simp only [promote,Cost.bind,Cost.read,l.target,src,Cost.edit,Cost.write,ret]
  refine ⟨keep,⟨size,?_⟩,?_⟩
  · intro z
    change get (paint (Roll.encode (c.height w) live xs,origin t x,
      p.setIfInBounds (num b) (Entry.idle true))).1.2.2 (num z) = _
    rw [reads,get_write _ _ _ _ (h.size.symm ▸ bound z)]
    split
    · next mem => exact (new_gate ok a l mem).symm
    · next away =>
      by_cases same : z = b
      · subst z
        have pending := a.pending ok l
        simp [data,pending.1,pending.2]
      rw [ite_eq_right (Names.injective.ne same),h.reads,old_gate ok a l same away]
  have := seed_cost d
  change 1 + ((seed d).2 + (1 + ((paint (Roll.encode (c.height w) live xs,origin t x,
      p.setIfInBounds (num b) (Entry.idle true))).2 + 0 + 1) + 1) + 1) + 1 ≤ _
  omega

def start (z : Roll.Data × ℕ) : Run (Roll.Data × Table) :=
  Cost.bind (Cost.extend z z.2 (Entry.idle false)) fun t =>
  Cost.bind (paint (t.1.1,0,t.2)) fun u =>
  ret (u.1,u.2.2)

theorem start_checked : Checked Bit start := by
  unfold start Entry.idle
  certify_cost [paint_checked]

def zero (_x : Node n m) := 0
def active (_x : Node n m) := true
def roots (c : Config (Node n m)) := Roll.encode zero active c.roots

theorem start_spec (c : Config (Node n m)) (M : Node n m → Node n m → Bit) :
    let N := Tree.capacity n m
    let u := start (roots c,N)
    u.1.1 = roots c ∧ Stores u.1.2 c (c.start M) ∧
      u.2 = 7 + 3*N + 8*c.roots.length := by
  intro N u
  let init := Array.replicate N (Entry.idle false)
  obtain ⟨keep,_,size,cost,reads⟩ :=
    paint_spec (lev := zero) (live := active) (xs := c.roots) 0
      (show init.size = Tree.capacity n m from Array.size_replicate)
  refine ⟨keep,⟨size,?_⟩,?_⟩
  · intro z
    change get (paint (roots c,0,init)).1.2.2 (num z) = _
    rw [roots,reads,data_initial]
    by_cases hz : z ∈ c.roots
    · rw [ite_eq_left hz,ite_eq_left hz]; rfl
    rw [ite_eq_right hz,ite_eq_right hz]
    simp [get,init,show num z < N from bound z]
  change 1 + 3*N + ((paint (roots c,0,init)).2 + 0 + 1) + 1 = _
  rw [roots,cost]
  omega

end GMP.Search.Tags
