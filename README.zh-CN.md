# 算术张量几何研究

**Gemini 4 Neon · ChatGPT 6.3 Astra · ZOU Yufeng**

[English](README.md) · [论文完整目录](CONTENTS.md) · [Lean 验证说明](lean/README.md) · [版本历史](history.md)

七篇论文共用一个 Lean 4 证明库，合计验证 173 项命名定理和引理。点击论文标题可查看该篇逐项证明了什么、还依赖哪些前提。论文正文为英文。

| 编号 | 研究主题 | 论文与证明 | 定理和引理 |
|:---:|---|---|---:|
| 01 | [近似稳定子秩的下界](papers/01-approximate-stabilizer-rank/README.md) | [PDF](papers/01-approximate-stabilizer-rank/approximate_stabilizer_rank.pdf) · [TeX](papers/01-approximate-stabilizer-rank/approximate_stabilizer_rank.tex) · [Lean](lean/Stabilizer.lean) | 12 |
| 02 | [交叉张量网络、阿贝尔群码与边界切片秩](papers/02-crossing-network-rigidity/README.md) | [PDF](papers/02-crossing-network-rigidity/crossing_network_and_code_rigidity.pdf) · [TeX](papers/02-crossing-network-rigidity/crossing_network_and_code_rigidity.tex) · [Lean](lean/Rigidity.lean) | 18 |
| 03 | [催化近似转换与多目标约束](papers/03-catalytic-approximate-slocc/README.md) | [PDF](papers/03-catalytic-approximate-slocc/catalytic_approximate_slocc.pdf) · [TeX](papers/03-catalytic-approximate-slocc/catalytic_approximate_slocc.tex) · [Lean](lean/Catalysis.lean) | 17 |
| 04 | [拟阵行列式、外幂张量与高斯宽度](papers/04-matroid-exterior-power-rank/README.md) | [PDF](papers/04-matroid-exterior-power-rank/matroid_exterior_power_rank.pdf) · [TeX](papers/04-matroid-exterior-power-rank/matroid_exterior_power_rank.tex) · [Lean](lean/Sectors.lean) | 32 |
| 05 | [非交换算术电路的稳健指数下界](papers/05-robust-noncommutative-circuits/README.md) | [PDF](papers/05-robust-noncommutative-circuits/robust_noncommutative_circuits.pdf) · [TeX](papers/05-robust-noncommutative-circuits/robust_noncommutative_circuits.tex) · [Lean](papers/05-robust-noncommutative-circuits/README.md#proof-map) | 55 |
| 06 | [非二分张量网络、扩张码与量子通信](papers/06-quantum-networks-and-codes/README.md) | [PDF](papers/06-quantum-networks-and-codes/quantum_information_atg.pdf) · [TeX](papers/06-quantum-networks-and-codes/quantum_information_atg.tex) · [Lean](papers/06-quantum-networks-and-codes/README.md#proof-map) | 22 |
| 07 | [数域转移障碍与两阶段矩阵乘积电路](papers/07-number-field-transfer/README.md) | [PDF](papers/07-number-field-transfer/number_field_transfer_barriers.pdf) · [TeX](papers/07-number-field-transfer/number_field_transfer_barriers.tex) · [Lean](papers/07-number-field-transfer/README.md#proof-map) | 17 |

## 如何理解结果

这是条件形式化。每项结论都由 Lean 从写明的定义和前提推导得出。核验不包含对所有前提的证明，也无法替代论文同行评审。声明数包含辅助引理，不能当作已完成的论文主定理数。

| 编号 | 机器已检查的推导 | 主要外部前提及未覆盖内容 |
|---|---|---|
| 01 | 相位与交换恒等式、分支平均、误差与熵估计、余项控制、有限长度秩下界 | 完整并行注入电路、部分迹估计、谱理论及三方稳定子标准形等。只讨论随长度衰减的容差。 |
| 02 | 叠加项数下界、正方形与交叉多胞体指数、循环群傅里叶求和、三项凹性估计和双误差下界 | 谱值的几何计算、整体局部酉变换、具体边界切片秩模型与退化单调性等。 |
| 03 | 对同一概率测度积分、消去催化剂、多目标不等式、逐项衰减、速率上极限和正方形极限 | 谱测度及关联不等式、张量限制关系及实例的几何取值。要求催化剂精确且无关联地返还。 |
| 04 | 有理混合、闭包与对偶、群平均、平衡扇区非零性推导、全序列极限及奇数阶指数差距 | 行列式和外幂的具体模型、拟阵整数分解性质、高斯期望恒等式及展平分解等。 |
| 05 | 系数窗口分解、圆弧估计、误差惩罚、二元提升、矩阵秩转移 | 谱理论、行列式符号的局部归一化、奇异值与矩阵增益的对应等。 |
| 06 | 边数计数、键维数不等式、切割匹配、分支选取、无边传输的保真度界 | 高斯积分、码的切割扩张性质、物理协议到张量分支的对应等。 |
| 07 | 整系数多项式、系数总量、证书与量词转移、两阶段电路界 | 数域与局部解析数据的实现、算术转移定理及谱估计等。 |

## 阅读时应注意

- 第 03 篇的逐项负指数与整条序列的统一指数衰减分开处理。后者需要正的统一速率间隔。
- 第 04 篇拼接扇区只需保证加权下界。证明使用这一较弱而充分的结论。
- 第 05 篇逐位置投影后比较绝对误差，不能把它解释成任意整体相关性都能保持。
- 第 06 篇比较单个切割时允许为不同切割选择不同的二分图。经典广播使用细化后的纯态分支。
- 第 07 篇的高度上界必须在定理允许的范围内。有限素位的证书预算不随精度指数变化。
- 每篇文末另列形式化范围、外部前提和贡献分工。七份稿件均未经同行评审。

## 贡献与引用

按本项目署名约定，Gemini 4 Neon 为第一作者，负责原始论证与初稿。ChatGPT 6.3 Astra 负责 Lean 条件形式化与论文修订。前两位是人工智能系统。ZOU Yufeng 发起并维护项目，协调论文整理和形式化工作。

七篇论文属于独立研究稿。引用单篇时请使用[论文目录](CONTENTS.md)中相应的引用文件，引用全套可使用[合集引用信息](CITATION.cff)。
