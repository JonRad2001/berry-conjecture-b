# Die stationäre Lösung für geometrische Wartezeiten

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Hilfslemma.** Die Herleitung benutzt dieselbe Wiener-Hopf-Zerlegung wie [Leiter](Leiter.md). Der Wechsel von Einzelzügen zu Serien ist durch Liuning Pengs Rekursion der Laufwerte in [FourFailures](FourFailures.md) motiviert. Für die spätere Anwendung ist die Gleichmäßigkeit für seltene Misserfolge wichtig.

## 1. Schritte und Leiterhöhen

Sei $0<q\le 1/2$, $p=1-q$. Bezeichne mit $D$ eine geometrisch verteilte Wartezeit mit $\Pr(D=l)=q p^{l-1}$, $l\ge1$. Betrachte den Schritt

$$
                   \zeta=(q D-1)/\sqrt p .
$$

Er hat Mittel null, Varianz eins, eine feste untere Schranke $-A$ und eine exponentiell abfallende obere Flanke, gleichmäßig in $q$. Der Schritt ist mit fester positiver Wahrscheinlichkeit kleiner als $-c$ und ebenso mit fester positiver Wahrscheinlichkeit größer als $c$. Alle Konstanten in dieser Notiz gelten gleichmäßig in $q$.

Verwende wie in Leiter §2 die erste strikt aufsteigende und erste schwach absteigende Leiterzeit $\tau_+,\tau_-$ der Teilsummen ab null, mit den nichtnegativen Überschreitungen $H_+,H_-$ und Mitteln $\ell_+,\ell_-$. Die beiden Höhen haben von null getrennte Mittel. Es gilt $0\le H_-\le A$ und $\Pr(H_+>r)\le C e^{-cr}$. Insbesondere ist

$$
        \Pr(\tau_\pm>k)\le C/\sqrt{1+k},\qquad
        \mathbb E(\tau_\pm\wedge k)\le C\sqrt k \qquad(k\ge1).       \tag{1}
$$

Zum Beweis sind Überschreitungen an einer vorab festgelegten oberen Grenze, bedingt auf den vorherigen Stand und den Übertritt, gleichmäßig exponentiell beschränkt. Dies folgt unmittelbar aus der Gedächtnislosigkeit von $D$. Der Übertritt nach unten ist beschränkt. Für die aufsteigende Zeit stoppe bei ihrem Erreichen, beim Unterschreiten von $-\sqrt k$ oder bei $k$. Das Mittel des Endwerts ist null. Sein positiver Teil hat erste und zweite Momente höchstens $C$, daher ist auch das erste Moment des negativen Teils beschränkt und die Wahrscheinlichkeit des unteren Austritts höchstens $C/\sqrt k$. Die zweite Potenz des negativen Teils ist höchstens $(\sqrt k+A)$ mal sein Betrag. Also ist das zweite Moment des Endwerts und damit die erwartete Stoppzeit höchstens $C\sqrt k$. Dies liefert die Schranke für die Zeit des Aufstiegs. Beim Abstieg stoppe entsprechend bei $\sqrt k$ auf der Gegenseite. Der negative Teil ist nun beschränkt, der positive hat beschränktes erstes Moment und die Wahrscheinlichkeit des oberen Austritts ist höchstens $C/\sqrt k$. Beim oberen Austritt ist der Endwert die Grenze plus eine Überschreitung mit beschränkten ersten beiden Momenten. Daher ist das zweite Moment des Endwerts wieder höchstens $C\sqrt k$. Das gibt beide Schwanzschranken, also fast sichere Endlichkeit und durch Summieren die zweite Behauptung in (1). Die Aussagen über die Höhen folgen aus den Übergängen und den möglichen ersten Schritten.

## 2. Die stationäre Funktion

Für $1/2\le\alpha,\beta\le2$ sei wie in Leiter (10)

$$
 \begin{aligned}
 P_{\alpha,\beta}(z)&=\frac{\ell_-}{\ell_+}
      \sum_{j\ge0}\mathbb E\min(\beta H_+,(z-\alpha L_j)_+),\\
 Q_{\alpha,\beta}(z)&=P_{\alpha,\beta}(z)-P_{\beta,\alpha}(-z),
                \qquad C_p=Q_{1,1},
 \end{aligned}                                                       \tag{2}
$$

wobei $L_j$ die Summe von $j$ unabhängigen Kopien von $H_-$ und $H_+$ von dieser Folge unabhängig ist. Die erwartete Zahl der $L_j$ in einem Intervall der Länge $d$ ist höchstens $C(1+d)$, wie in Leiter §3. Die Zerlegung am ersten Maximum aus Leiter §2 gilt unverändert. Tatsächlich sind bei jedem festen Zeithorizont die Wörter jetzt abzählbar und die Gewichte summieren sich absolut. Die Operatorzerlegung bei Zeitgewicht eins folgt durch monotone Konvergenz auf beschränkten nichtnegativen Funktionen aus der Identität für Zeitgewicht unter eins, nach Ausmultiplizieren der beiden Differenzen. Für linear wachsende Funktionen folgt sie ebenso wegen der integrierbaren Schritte und Höhen.

Damit gilt wie in Leiter §3 für die Vorzeichenteile $[v]^+=\max(v,0)$ und $[v]^-=\min(v,0)$

$$
 Q_{\alpha,\beta}(z)=
    \mathbb E[Q_{\alpha,\beta}(z+\alpha\zeta)]^+
    +\mathbb E[Q_{\alpha,\beta}(z-\beta\zeta)]^- .                   \tag{3}
$$

Der Beweis benötigt keine obere Schranke für die positive Höhe. Die Summe in (2) wird durch Anwendung des absteigenden Differenzoperators bis auf den ersten Summanden aufgehoben. Die beiden verbleibenden aufsteigenden Differenzoperatoren vernichten die lineare Funktion. Wegen der Positivität von $P_{\alpha,\beta}$ auf der positiven Halbachse und seines Verschwindens auf der anderen sind dies die richtigen Vorzeichenteile.

Der positive Teil in (2) hat für $z\ge0$ die rechte Ableitung

$$
 \frac{\ell_-}{\ell_+}
 \sum_{j\ge0}\mathbb E\mathbf1_{\{\alpha L_j\le z<\alpha L_j+\beta H_+\}} .
$$

Die Intervallschranke für die $L_j$ und das beschränkte erste Moment von $H_+$ geben eine obere Konstante. Für die untere Schranke wähle den letzten Index mit $\alpha L_j\le z$. Der nächste Schritt ist höchstens $2A$, während $\Pr(\beta H_+>2A)\ge c>0$ schon wegen des ersten Schritts. Die Ableitungsformel ist durch lokale absolute Konvergenz gerechtfertigt, und alle sich ergebenden Steigungsschranken gelten auch für endliche Differenzen. Somit ist die Funktion $Q$ überall streng wachsend mit Steigungen zwischen zwei festen positiven Konstanten. Die Lipschitzkonstante in beiden Parametern an Stelle $z$ ist höchstens $C(1+|z|)$, wie in Leiter §3. Bei der Änderung von $\alpha$ kommen nur Summanden mit aktiver Steigung vor. Dort ist $\alpha L_j\le z$. Bei der Änderung von $\beta$ genügt die erwartete Summe von $H_+$ über $\alpha L_j\le z$.

Für $z\ge0$ sei $(\nu,\lambda)=(\alpha,\beta)$, sonst $(\beta,\alpha)$. Wie in Leiter (3) gilt

$$
            |Q_{\alpha,\beta}(z)-\lambda C_p(z/\nu)|
                           \le C|\alpha-\beta| .                     \tag{4}
$$

Denn bei festem $H_+$ stimmen die gesättigten Summanden überein. Für die übrigen relevanten Summanden beträgt die Differenz höchstens $C|\alpha-\beta|H_+$. Deren erwartete Zahl bei festem $H_+$ ist höchstens $C(1+H_+)$. Das zweite Moment ist beschränkt.

### 2.1 Steigung in großer Entfernung

Wir benötigen nur eine gleichmäßige Abnahme mit einer beliebigen festen positiven Potenz. Es gilt für die rechte Steigung

$$
                       |C_p'(z)-1|\le C(1+z)^{-1/4}\qquad(z\ge0).     \tag{5}
$$

Setze $U(z)=\sum_{j\ge0}\Pr(L_j\le z)$ und $F(z)=U(z)-z/\ell_-$. Wie in Leiter §4 ist $F$ auf $z\ge0$ beschränkt und harmonisch für die homogenen Schritte. Auf $z<0$ ist $F(z)=-z/\ell_-$. Die Schranke benutzt die beschränkte absteigende Überschreitung und die Harmonie die Faktorisierung aus §2.

Die Summe von $d$ unabhängigen Wartezeiten hat maximale Punktmasse höchstens $Cq/\sqrt d$. Tatsächlich ist die Masse bei $l\ge d$ gleich

$$
       \binom{l-1}{d-1}q^d p^{l-d}=\frac dl\Pr(\operatorname{Bin}(l,q)=d).
$$

Die Verteilung ist unimodal, denn der Quotient der Masse bei $l+1$ und bei $l$ ist $lp/(l-d+1)$. Für $d\ge2$ liegt ein Modus bei $l$ mit $c d/q\le l\le C d/q$. Am Modus genügt die übliche Stirling-Schranke $C/\sqrt{l p q}$ für die maximale Binomialmasse. Für $d=1$ gilt die Angabe direkt.

Für großes $z$ benutze ab zwei möglichen ersten Ergebnissen $z+\zeta_j,z+\zeta_k$ mit $\zeta_l=(ql-1)/\sqrt p$ noch $\lfloor c_0 z\rfloor$ Schritte, mit kleiner fester Konstante $c_0>0$. Weil die Abwärtsschritte beschränkt sind, bleibt das Argument auf sämtlichen Wegen positiv. Die beiden Verteilungen unterscheiden sich um eine Verschiebung von $j-k$ Gitterstellen. Die Unimodalität und die Schranke für die größte Masse ergeben mit der Harmonie

$$
      |F(z+\zeta_j)-F(z+\zeta_k)|
                      \le C q |j-k|/\sqrt z .
$$

Mittelung in $k$ liefert $|F(z+\zeta_j)-F(z)|\le C(1+q j)/\sqrt z$.

Betrachte nun $F(z)-F(z-H_+)$. Für $H_+\le z/2$ und $\tau_+\le\lfloor\sqrt z\rfloor$ addiere die Änderungen längs der Punkte $z-S_i$, $0\le i\le\tau_+$, wobei $S_i$ die Teilsummen der Schritte sind. Die Argumente liegen stets bei mindestens $z/2$. Für die einzelnen Differenzen verwendet man die letzte Schranke in umgekehrter Richtung vom jeweiligen neuen Punkt aus. Die erwartete Summe der Faktoren $1+q D_i$ bis $\tau_+\wedge\lfloor\sqrt z\rfloor$ ist zweimal die erwartete gestoppte Länge, weil die Entscheidung, den Schritt noch zu lesen, jeweils vorher feststeht. Nach (1) kostet dieser Teil also $C z^{-1/4}$. Der Rest kostet wegen (1), des exponentiellen Schwanzes der Höhe und der Schranken für $F$ ebenfalls höchstens $C z^{-1/4}$. In der Ableitungsformel zu (2) ist

$$
              C_p'(z)=\frac{\ell_-}{\ell_+}
                        (U(z)-\mathbb E U(z-H_+)).
$$

Der lineare Anteil gibt genau eins. Das beweist (5).

## 3. Gemittelte Lösung

Schreibe $m_+=\beta/\alpha,\ m_-=\alpha/\beta$, $\epsilon=\operatorname{sgn}z$ und $K(z)=Q_{\alpha,\beta}(z)-m_\epsilon z$. Sei $\xi_0=\alpha(B_1-B_2)+\beta(B_3-B_4)$ genau wie in Linear §5.1 mit Dichte $\Pr(H_->r)/\ell_-$ für die unabhängigen $B_i$ auf $r\ge0$. Alle vier sind beschränkt. Außerhalb eines festen Intervalls gilt

$$
        \bar K(z):=\mathbb E_{\xi_0}K(z+\xi_0)
           =d_\epsilon+\delta_\epsilon(z),\qquad
        |\delta_\epsilon(z)|\le C e^{-c|z|} ,                        \tag{6}
$$

mit denselben Formeln für $d_\pm$ wie in Linear (20), diesmal für die Leiterhöhen dieser Notiz. Die Reste haben in $z,\alpha,\beta$ lokale Lipschitzkonstanten höchstens $C e^{-c|z|}$, nach Verkleinerung der positiven Konstante $c$.

In der Tat liefert die Rechnung aus Linear §5.1 für hinreichend großes positives $z$ mit $v=z+\alpha B_1+\beta(B_3-B_4)$ den Zusatz

$$
               \delta_+(z)=\frac1{2\alpha\ell_+}
                          \mathbb E(\beta H_+-v)_+^2 .
$$

Denn die über dem oberen Integrationsrand liegende Spitze muss hierbei noch berücksichtigt werden. Die exponentielle Schranke einschließlich der Parameteränderungen folgt direkt aus dem Schwanz von $H_+$. Die negative Seite ist gespiegelt.

Insbesondere ist $K$ selbst beschränkt, durch die Lipschitzschranke in §2 und die beschränkte Verschiebung in (6). Außerdem ergibt sich aus (4) und (5), für jedes feste $C_0$,

$$
        \sup_{|d|\le C_0}|K(z+d)-K(z)|
              \le C\big(|\alpha-\beta|+(1+|z|)^{-1/4}\big).          \tag{7}
$$

Bei der Anwendung muss die exponentielle Restfunktion aus (6) erhalten bleiben. Schreibe $\bar Q^\pm(z)=\mathbb E_{\xi_0}[Q_{\alpha,\beta}(z+\xi_0)]^\pm$. Für hinreichend großes positives $z$ gilt exakt

$$
 \mathbb E\big[\delta_+(z+\alpha\zeta)-\delta_+(z)\big]
                         +\mathbb E\bar Q^-(z-\beta\zeta)=0 .         \tag{8}
$$

Dies folgt durch Mitteln von (3) mit unveränderter Verschiebung und Subtraktion der affinen Funktion $m_+ z+d_+$. Sämtliche eigenen Folgezustände bleiben auf derselben Halbgeraden, weil der Abwärtsschritt des gewählten Arms beschränkt ist. Der gegnerische Arm kann sie mit einem langen Lauf verlassen. Auf der negativen Seite vertauscht man die Rollen und erhält die gespiegelte Gleichung. $\square$
