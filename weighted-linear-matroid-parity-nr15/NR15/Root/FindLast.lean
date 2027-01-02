import NR15.Root.Window

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

def PortRun (F : Type) [Field F] [DecidableEq F] (t : View) (d b : Clan) (j k : ℕ) :=
  Job.Path (shift F) go (t,d,true,0) (t,b,false,j) ((t.1+1)*k) k

theorem endAt {t : View} (e : project t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 d =
    (t,d,false,j)) : PortRun F t d d j 1 := by
  have q := Shift (F:=F) t d
  rw [e] at q
  rw [PortRun,mul_one]; exact .single rfl q

theorem portStep {t : View} (e : project t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 d =
    (t,a,true,0)) (p : PortRun F t a b j k) : PortRun F t d b j (k+1) := by
  have q := Shift (F:=F) t d
  rw [e] at q
  rw [PortRun,mul_add,mul_one,add_comm (_ * _)]
  exact .more rfl q p

theorem findLast (G : Shows S h g v) (z : Windows S W) (p : ℕ)
    (e : Last S n i) (q : Quiet S h v u d) :
    ∃ b w j k, PortRun F (pane h g W p i) d b j k ∧ Quiet S h v w b ∧
      Last (S.filter fun y => v y ≠ p) n j ∧
      capacity S w + k = capacity S u + 1 := by
  suffices ∀ m, capacity S u = m → ∃ b w j k, PortRun F (pane h g W p i) d b j k ∧
      Quiet S h v w b ∧ Last (S.filter fun y => v y ≠ p) n j ∧
      capacity S w + k = capacity S u + 1 from this _ rfl
  intro m
  induction m generalizing u d with
  | zero =>
    intro U
    have a : i = 0 := by
      by_contra t
      exact (card_pos.mpr ⟨_,q.self_mem (e.found t).1⟩).ne' U
    subst i
    refine ⟨d,u,0,1,endAt ?_,q,e.none _ _,rfl⟩
    simp [project,pane]
  | succ m ih =>
    intro U
    by_cases t : i = 0
    · subst i
      refine ⟨d,u,0,1,endAt ?_,q,e.none _ _,rfl⟩
      simp [project,pane]
    have hi := (e.found t).1
    have H := G _ hi
    by_cases r : v i = p
    · let j := before W (u i)
      have s : Last S (u i) j := z _
      by_cases J : j = 0
      · refine ⟨d,u,j,1,endAt ?_,q,q.pass e t s r (.inl J),rfl⟩
        simp [project,pane,q.get hi,t,H,r,show before W (u i) = 0 from J,J]
      have H' : stamp h g (before W (u i)) = v j := G _ (s.found J).1
      by_cases c : v j = p
      · obtain ⟨y,a⟩ := q.bind hi s J (r.trans c.symm)
        obtain ⟨b,w,l,k,v₀,h₀,f₀,m₀⟩ := ih y (by omega)
        refine ⟨b,w,l,k+1,portStep ?_ v₀,h₀,f₀,by omega⟩
        have r' : leader h d (before W (u i)) = u j := q.get (s.found J).1
        simp [project,pane,q.get hi,t,H,r,H',c,r',show before W (u i) ≠ 0 from J]
      refine ⟨d,u,j,1,endAt ?_,q,q.pass e t s r (.inr c),rfl⟩
      simp [project,pane,q.get hi,t,H,r,H',c,j] at *
    refine ⟨d,u,i,1,endAt ?_,q,e.unblocked r,rfl⟩
    simp [project,pane,H,r]

end NR15.Root.Index
