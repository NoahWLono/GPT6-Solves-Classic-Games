import DoubleSix.Process
import DoubleSix.Guard

/-! Integrability of monitored play. Opposing choices may vary by time
and history. Both terminal parts are separately summable with a uniform
bound on their sum, and the residual goes to zero. -/
namespace DoubleSix.Flow
open DoubleSix.Plan DoubleSix.Monitor
open Finset Filter Topology

variable {S : Type} [Fintype S] {policy : S → Plan.Tree S} {x h : S → ℝ}

def Secures (policy : S → Plan.Tree S) (x : S → ℝ) :=
  ∀ s, (∃ A u v, Play policy s A u v) ∧
    ∃ K : ℝ, ∀ A u v, Play policy s A u v →
      Summable (fun n => A n unit) ∧ Tendsto (fun n => A n x) atTop (𝓝 0) ∧
      Summable u ∧ Summable v ∧ (∑' n, u n) + (∑' n, v n) ≤ K ∧
      x s ≤ (∑' n, u n) - (∑' n, v n)

theorem integrable (good : Local policy x h) (bd : ∀ s, |x s| ≤ 3) : Secures policy x := by
  classical
  intro s
  refine ⟨nonempty _ good.legal s,?_⟩
  let diff (i : S) := h i - risk h (policy i)
  obtain ⟨i,_,low⟩ := exists_min_image univ diff ⟨s,mem_univ _⟩
  obtain ⟨j,_,hi⟩ := exists_max_image univ (fun r => cost (policy r)) ⟨s,mem_univ _⟩
  let d := diff i
  let C := max 0 (cost (policy j))
  have pos : 0 < d := sub_pos.mpr (good.drift _)
  have pc : 0 ≤ C := le_max_left _ _
  have gap (r : S) : risk h (policy r) + d ≤ h r := by
    have w : d ≤ h r - risk h (policy r) := low r (mem_univ _)
    linarith
  have costBound (r : S) : cost (policy r) ≤ C := le_max_of_le_right (hi r (mem_univ _))
  refine ⟨C * (h s/d),?_⟩
  intro A u v play
  have obs (n : ℕ) := bounds policy good bd gap costBound (play.2 n)
  let m (n : ℕ) := A n unit
  let credit (n : ℕ) := A n h / d
  let promise (n : ℕ) := A n x
  have init : credit 0 = h s/d := by simp [credit,play.1,one]
  have claim : promise 0 = x s := by simp [promise,play.1,one]
  have drift (n : ℕ) : credit (n+1) + m n ≤ credit n := by
    unfold credit m
    rw [le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    linarith [(obs n).drift]
  have part := Guard.security m credit (fun _ => 0) u v promise C 0 0
    (fun n => ⟨(obs n).mass,div_nonneg (obs n).nonneg pos.le,le_rfl,(obs n).pos,(obs n).neg⟩)
    drift (fun n => (obs n).exits) (fun n => (obs n).small) (by norm_num)
    (fun n => by simpa [promise] using (obs n).value)
  obtain ⟨sm,total,pu,pv,vanish,law⟩ := part
  rw [claim] at law
  rw [init] at total
  refine ⟨sm,vanish,pu,pv,?_,law⟩
  rw [← pu.tsum_add pv]
  have ex : (∑' n, (u n + v n)) ≤ ∑' n, C * m n :=
    (pu.add pv).tsum_le_tsum (fun n => (obs n).exits) (sm.mul_left C)
  rw [tsum_mul_left] at ex
  exact ex.trans (mul_le_mul_of_nonneg_left total pc)

#print axioms integrable
end DoubleSix.Flow
