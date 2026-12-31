# ScienceLean en español

**¿La conclusión se desprende de los datos?** ScienceLean permite escribir qué se midió, qué reglas se aplican y qué se afirmó. Después compara la afirmación con lo que se puede calcular. No necesitás escribir una demostración en Lean.

Por ejemplo, si un trabajo dice «la mayoría de los cinco modelos fue significativa», podés transcribir los cinco valores p y el umbral. Si solo dos cumplen, ScienceLean señala la contradicción. Eso refuta **la frase sobre la mayoría**, no la hipótesis científica entera.

## Elegí por dónde empezar

| Quiero… | Abrí esto | Qué vas a encontrar |
|---|---|---|
| Entender un resultado sin instalar nada | [Auditar un paper, paso a paso](auditar-un-paper.md) | Una tabla chica y un caso real con el informe explicado. |
| Probar una medición | [Circuito de ejemplo](../circuit.sci) | Cómo cambia el resultado al cambiar la tolerancia. |
| Escribir mi propio estudio | [Referencia del lenguaje](../Language.md) | Sintaxis, ejemplos y límites de cada operación, en inglés. |
| Saber qué está demostrado | [Cobertura formal](../FORMAL.md) | Qué propiedad se probó y qué quedó afuera. |
| Ver qué falta | [Hoja de ruta](../ROADMAP.md) | Trabajo pendiente, no funcionalidades disponibles. |

## Qué hace cada parte

| Parte | Responsabilidad |
|---|---|
| **Archivo `.sci`** | Es el estudio escrito en texto. Podés revisarlo contra la fuente antes de ejecutar nada. |
| **ScienceLean** | Es el lenguaje y la herramienta que interpreta el archivo, hace los cálculos y presenta el informe. En las auditorías genera la evidencia. |
| **ScienceLib** | Reúne definiciones, funciones y teoremas que se reutilizan en distintos estudios. |
| **Lean 4** | Comprueba las demostraciones. No decide si se copió bien una tabla o si el estudio eligió el método adecuado. |

Una persona o una IA puede preparar la transcripción. El comando `audit` recibe el `.sci`, no el PDF. La IA no es necesaria para ejecutar el estudio.

## Tu primera medición

En [circuit.sci](../circuit.sci), una fuente de 12 V entrega 2 A durante 5 segundos. El modelo predice **120 J**. El medidor indica **118 J ± 3 J**. ¿Entra la predicción en el intervalo?

Desde la raíz de `sciencelean/roadmap`, con Lean 4.10.0 y una terminal compatible con `sh` (o con [Docker](../README.md#-prefer-docker)):

```sh
sh science.sh circuit.sci
```

```text
power = 24 W
energy = 120 J
energy: within
```

`within` significa que 120 está entre 115 y 121. Probá cambiar `± 3 J` por `± 1 J` en una copia del archivo. La predicción sigue siendo 120 J, pero el intervalo pasa a ser de 117 a 119 J y el resultado cambia a `outside`.

## Qué es experimental

Podés dejar esta parte para después. No hace falta para auditar un paper.

- **Buscar fórmulas:** [regresión simbólica](../symbolic.sci) propone expresiones a partir de ejemplos. Un buen ajuste no establece una ley universal.
- **Poner a prueba un modelo:** [selección y evaluación](../scoring.sci) separa los datos de ajuste, selección y prueba. [Diseño de experimentos](../design.sci) busca mediciones que distingan modelos.
- **Reutilizar resultados:** [redes de conocimiento](../examples/knowledge/work.sci) permiten seguir las dependencias de un cálculo y revisar qué cambia si falla una premisa.

**Siguiente paso:** [leer una auditoría real](auditar-un-paper.md) · [Volver al proyecto](../README.md)
